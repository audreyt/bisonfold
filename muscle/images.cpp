#include "images.h"
#include "muscle.h"
#include "vision.h"

#include <mlx/mlx.h>

#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <stdexcept>
#include <string_view>
#include <utility>

namespace {
using Bytes = std::vector<uint8_t>;
constexpr size_t image_limit = 4 << 20, total_limit = 8 << 20;

struct Request {
    uint32_t offset;
    std::vector<Bytes> photos;
};

unsigned digit(char c) {
    if ('A' <= c && c <= 'Z') return c - 'A';
    if ('a' <= c && c <= 'z') return c - 'a' + 26;
    if ('0' <= c && c <= '9') return c - '0' + 52;
    if (c == '+') return 62;
    if (c == '/') return 63;
    throw std::invalid_argument("invalid base64 character");
}

Bytes base64(std::string_view text, size_t remaining) {
    if (text.empty() || text.size() % 4)
        throw std::invalid_argument("invalid base64 length");
    size_t padding = text.ends_with("==") ? 2 : text.ends_with('=') ? 1 : 0;
    size_t size = text.size() / 4 * 3 - padding;
    if (size > image_limit || size > remaining)
        throw std::invalid_argument("image size limit exceeded");
    text.remove_suffix(padding);
    Bytes bytes;
    bytes.reserve(size);
    unsigned bits = 0, used = 0;
    for (char c : text) {
        bits = (bits << 6) | digit(c);
        used += 6;
        if (used >= 8) {
            used -= 8;
            bytes.push_back(uint8_t(bits >> used));
        }
    }
    if (bits & ((1u << used) - 1))
        throw std::invalid_argument("nonzero base64 padding bits");
    return bytes;
}

Bytes decode(std::string_view url, size_t remaining) {
    constexpr std::string_view jpeg = "data:image/jpeg;base64,", png = "data:image/png;base64,",
                               webp = "data:image/webp;base64,";
    auto comma = url.find(',');
    if (comma == url.npos)
        throw std::invalid_argument("missing image data");
    auto prefix = url.substr(0, comma + 1);
    if (prefix != jpeg && prefix != png && prefix != webp)
        throw std::invalid_argument("invalid image data URL");
    auto bytes = base64(url.substr(prefix.size()), remaining);
    std::string_view data(reinterpret_cast<const char *>(bytes.data()), bytes.size());
    if ((prefix == jpeg && data.starts_with("\xff\xd8\xff")) ||
        (prefix == png && data.starts_with("\x89PNG\r\n\x1a\n")) ||
        (prefix == webp && data.starts_with("RIFF") && data.size() >= 12 && data.substr(8, 4) == "WEBP"))
        return bytes;
    throw std::invalid_argument("image type does not match file signature");
}

Request parse(std::string_view body) {
    Request request;
    if (body.size() < sizeof request.offset)
        throw std::invalid_argument("missing image offset");
    // The worker protocol requires a little-endian host. The body need not be aligned.
    std::memcpy(&request.offset, body.data(), sizeof request.offset);
    body.remove_prefix(sizeof request.offset);
    size_t remaining = total_limit;
    for (;;) {
        auto end = body.find('\n');
        if (end == 0 || body.empty() || request.photos.size() == 4)
            throw std::invalid_argument("invalid image list");
        request.photos.push_back(decode(body.substr(0, end), remaining));
        remaining -= request.photos.back().size();
        if (end == body.npos)
            return request;
        body.remove_prefix(end + 1);
    }
}

std::filesystem::path weights(const std::string &dir) {
    if (const char *path = std::getenv("BISON_VISION_WEIGHTS"); path && *path)
        return path;
    auto text = std::filesystem::path(dir).lexically_normal();
    if (!text.has_filename())
        text = text.parent_path();
    return text.parent_path() / "vision/vision.safetensors";
}
} // namespace

std::vector<uint32_t> ImageCache::prepare(const std::string &dir, std::string_view body) {
    pending = false;
    auto request = parse(body);
    auto path = weights(dir);
    std::error_code error;
    if (!std::filesystem::is_regular_file(path, error)) {
        clear();
        return {1, 0};
    }
    if (request.photos != compressed) {
        clear();
        if (issued == UINT32_MAX)
            throw std::overflow_error("image ids exhausted");
        ImageSequence next;
        for (const auto &photo : request.photos) {
            auto features = bisonvision::encode(path.string(), photo);
            if (features.ndim() != 2 || features.shape(0) <= 0 || features.shape(1) != 5376)
                throw std::runtime_error("unexpected vision projection");
            mlx::core::eval(features);
            next.projected.push_back(std::move(features));
        }
        next.id = ++issued;
        compressed = std::move(request.photos);
        last = std::move(next);
    }
    last.offset = request.offset;
    std::vector<uint32_t> reply{uint32_t(last.projected.size() + 1), last.id};
    for (const auto &features : last.projected)
        reply.push_back(features.shape(0));
    pending = true;
    return reply;
}

const ImageSequence *ImageCache::consume() {
    if (!std::exchange(pending, false))
        throw std::invalid_argument("no prepared images");
    return &last;
}

void ImageCache::clear() {
    pending = false;
    compressed.clear();
    last = {};
}

void ImageSequence::validate(const bison_pass &pass) const {
    const auto &prefix = pass.turns.at(0);
    if (prefix.row || prefix.place || prefix.rows >= pass.ids.size() || pass.kept > prefix.rows ||
        pass.turns.size() < 2 || pass.turns[1].row != prefix.rows || pass.turns[1].place != prefix.rows ||
        pass.full.at(0).row || pass.full.front().rows != prefix.rows)
        throw std::invalid_argument("invalid image prefix length");

    // The same token ids can occur in ordinary text outside this exact span.
    size_t at = offset;
    const auto expect = [&](int32_t token) {
        if (at >= prefix.rows || pass.ids[at] != token)
            throw std::invalid_argument("invalid image placeholder");
        ++at;
    };
    for (const auto &features : projected) {
        expect(255999);
        for (int i = 0; i < features.shape(0); ++i)
            expect(258880);
        expect(258882);
    }
}
