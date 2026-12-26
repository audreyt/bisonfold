#pragma once

#include <CoreFoundation/CoreFoundation.h>
#include <CoreGraphics/CoreGraphics.h>
#include <ImageIO/ImageIO.h>

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <memory>
#include <span>
#include <stdexcept>
#include <string_view>
#include <type_traits>
#include <utility>
#include <vector>

namespace bisonvision::image {

constexpr int patch = 16, pool = 3, budget = 560;

struct Size {
    int width, height;

    Size target() const {
        constexpr int step = patch * pool;
        const double scale = std::sqrt(double(budget * step * step) / (double(width) * height));
        int cols = int(width * scale / step), rows = int(height * scale / step);
        if (!cols)
            return {step, std::min(height / width, budget) * step};
        if (!rows)
            return {std::min(width / height, budget) * step, step};
        return {cols * step, rows * step};
    }
};

using Pixel = std::array<uint8_t, 4>;
struct Bitmap {
    Size size;
    std::vector<Pixel> pixels;
};

template <typename T>
auto owned(T ref) {
    if (!ref)
        throw std::invalid_argument("could not decode image");
    return std::unique_ptr<std::remove_pointer_t<T>, decltype(&CFRelease)>(ref, CFRelease);
}

inline int property(CFDictionaryRef dict, CFStringRef key) {
    auto number = static_cast<CFNumberRef>(CFDictionaryGetValue(dict, key));
    int value;
    if (!number || CFGetTypeID(number) != CFNumberGetTypeID() ||
        !CFNumberGetValue(number, kCFNumberIntType, &value))
        return 0;
    return value;
}

inline Bitmap decode(std::span<const uint8_t> bytes) {
    if (bytes.empty() || bytes.size() > 32u * 1024 * 1024)
        throw std::invalid_argument("empty image or more than 32 MiB");
    // ImageIO can report a complete frame even for a partial data stream.
    // Check the container boundary independently before handing it to ImageIO.
    const std::string_view raw(reinterpret_cast<const char *>(bytes.data()), bytes.size());
    const bool png = raw.starts_with("\x89PNG\r\n\x1a\n") && raw.ends_with("IEND\xae\x42\x60\x82");
    const bool jpeg = raw.starts_with("\xff\xd8\xff") && raw.ends_with("\xff\xd9");
    const bool webp = raw.size() >= 12 && raw.starts_with("RIFF") && raw.substr(8, 4) == "WEBP" &&
                      (bytes[4] | bytes[5] << 8 | bytes[6] << 16 | uint32_t(bytes[7]) << 24) == raw.size() - 8;
    if (!png && !jpeg && !webp)
        throw std::invalid_argument("expected complete PNG, JPEG or WebP");
    const auto data = owned(CFDataCreateWithBytesNoCopy(nullptr, bytes.data(), bytes.size(), kCFAllocatorNull));
    const auto src = owned(CGImageSourceCreateWithData(data.get(), nullptr));

    // Inspect the first frame before asking ImageIO for any pixels.
    const auto info = owned(CGImageSourceCopyPropertiesAtIndex(src.get(), 0, nullptr));
    const int width = property(info.get(), kCGImagePropertyPixelWidth);
    const int height = property(info.get(), kCGImagePropertyPixelHeight);
    if (width <= 0 || height <= 0 || width > 16384 || height > 16384 || width * height > 32 * 1024 * 1024)
        throw std::invalid_argument("invalid image dimensions or image exceeds 32 MP / 16384 per side");

    const auto frame = owned(CGImageSourceCreateImageAtIndex(src.get(), 0, nullptr));
    if (CGImageGetWidth(frame.get()) != size_t(width) || CGImageGetHeight(frame.get()) != size_t(height) ||
        CGImageSourceGetStatusAtIndex(src.get(), 0) != kCGImageStatusComplete)
        throw std::invalid_argument("incomplete or inconsistent image");

    // Transform the original pixel grid in Quartz coordinates (origin at bottom left).
    const int orientation = property(info.get(), kCGImagePropertyOrientation);
    const bool swap = orientation >= 5 && orientation <= 8;
    const Size size = swap ? Size{height, width} : Size{width, height};
    const CGFloat w = size.width, h = size.height;
    const CGAffineTransform transforms[] = {
        {1, 0, 0, 1, 0, 0}, {-1, 0, 0, 1, w, 0}, {-1, 0, 0, -1, w, h}, {1, 0, 0, -1, 0, h},
        {0, -1, -1, 0, w, h}, {0, -1, 1, 0, 0, h}, {0, 1, 1, 0, 0, 0}, {0, 1, -1, 0, w, 0},
    };
    Bitmap out{size, std::vector<Pixel>(width * height, Pixel{255, 255, 255, 255})};
    const auto rgb = owned(CGColorSpaceCreateWithName(kCGColorSpaceSRGB));
    const auto ctx = owned(CGBitmapContextCreate(out.pixels.data(), size.width, size.height, 8,
                                                 size.width * sizeof(Pixel), rgb.get(),
                                                 uint32_t(kCGBitmapByteOrder32Big) | kCGImageAlphaPremultipliedLast));
    if (orientation >= 2 && orientation <= 8)
        CGContextConcatCTM(ctx.get(), transforms[orientation - 1]);
    CGContextDrawImage(ctx.get(), CGRectMake(0, 0, width, height), frame.get());
    return out;
}

// Catmull-Rom, widened for antialiased reduction. Match the processor's
// byte-valued bicubic resize, including rounding between the two passes.
inline double cubic(double distance) {
    const double x = std::abs(distance);
    if (x < 1)
        return 1 + x * x * (1.5 * x - 2.5);
    if (x < 2)
        return -0.5 * (x - 1) * (x - 2) * (x - 2);
    return 0;
}

struct Filter {
    int first;
    std::vector<int> weights;
    static constexpr int unit = 1 << 22;

    Filter(int source, int target, int i) {
        const double ratio = double(source) / target, radius = std::max(ratio, 1.0);
        const double center = (i + 0.5) * ratio - 0.5;
        first = std::max(0, int(std::ceil(center - 2 * radius)));
        const int last = std::min(source - 1, int(std::floor(center + 2 * radius)));
        const auto weight = [&](int j) { return cubic((j - center) / radius); };
        double sum = 0;
        for (int j = first; j <= last; ++j)
            sum += weight(j);
        weights.reserve(last - first + 1);
        for (int j = first; j <= last; ++j)
            weights.push_back(int(std::round(weight(j) * unit / sum)));
    }

    Pixel apply(const Pixel *line, int stride) const {
        int sums[3] = {unit / 2, unit / 2, unit / 2};
        int j = first;
        for (int weight : weights) {
            const auto &p = line[j++ * stride];
            for (int c = 0; c < 3; ++c)
                sums[c] += weight * p[c];
        }
        Pixel out{};
        for (int c = 0; c < 3; ++c)
            out[c] = uint8_t(std::clamp(sums[c] / unit, 0, 255));
        return out;
    }
};

inline Bitmap resize(Bitmap src) {
    const auto [w, h] = src.size;
    const auto target = src.size.target();
    const int tw = target.width, th = target.height;
    if (tw != w) {
        std::vector<Filter> horizontal;
        for (int x = 0; x < tw; ++x)
            horizontal.emplace_back(w, tw, x);
        std::vector<Pixel> rows(tw * h);
        for (int y = 0; y < h; ++y)
            for (int x = 0; x < tw; ++x)
                rows[y * tw + x] = horizontal[x].apply(src.pixels.data() + y * w, 1);
        src.pixels = std::move(rows);
    }
    if (th != h) {
        std::vector<Pixel> result(tw * th);
        for (int y = 0; y < th; ++y) {
            const Filter vertical(h, th, y);
            for (int x = 0; x < tw; ++x)
                result[y * tw + x] = vertical.apply(src.pixels.data() + x, tw);
        }
        src.pixels = std::move(result);
    }
    src.size = target;
    return src;
}

} // namespace bisonvision::image
