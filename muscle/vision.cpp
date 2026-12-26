#include "vision.h"
#include "vision_image.h"

#include <cmath>
#include <optional>
#include <stdexcept>
#include <vector>

namespace bisonvision {
namespace {

namespace mx = mlx::core;
using mx::array;
using image::patch;
using image::pool;

constexpr int heads = 16, dim = 72, hidden = heads * dim, intermediate = 4304;
constexpr int channels = patch * patch * 3;
constexpr float eps = 1e-6f;

struct Block {
    array q, k, v, o, q_norm, k_norm, gate, up, down;
    array before_attn, after_attn, before_mlp, after_mlp;
};

struct Tower {
    std::string path;
    array input, positions, bias, scale, projection;
    std::vector<Block> blocks;
};

Tower load(const std::string &path) {
    const auto weights = mx::load_safetensors(path).first;
    std::vector<array> used;
    const auto get = [&](const std::string &key, const mx::Shape &shape) {
        auto it = weights.find("model." + key);
        if (it == weights.end() || it->second.shape() != shape)
            throw std::runtime_error("missing or misshaped vision tensor: model." + key);
        used.push_back(it->second);
        return it->second;
    };
    const std::string base = "vision_tower.";
    Tower tower{path,
                get(base + "patch_embedder.input_proj.weight", {hidden, channels}),
                get(base + "patch_embedder.position_embedding_table", {2, 10240, hidden}),
                get(base + "std_bias", {hidden}), get(base + "std_scale", {hidden}),
                get("embed_vision.embedding_projection.weight", {5376, hidden}), {}};
    for (int i = 0; i < 27; ++i) {
        const auto layer = base + "encoder.layers." + std::to_string(i) + ".";
        const auto attn = layer + "self_attn.";
        const auto matrix = [&](const std::string &name) {
            return get(attn + name + "_proj.linear.weight", {hidden, hidden});
        };
        tower.blocks.push_back({
            matrix("q"), matrix("k"), matrix("v"), matrix("o"),
            get(attn + "q_norm.weight", {dim}), get(attn + "k_norm.weight", {dim}),
            get(layer + "mlp.gate_proj.linear.weight", {intermediate, hidden}),
            get(layer + "mlp.up_proj.linear.weight", {intermediate, hidden}),
            get(layer + "mlp.down_proj.linear.weight", {hidden, intermediate}),
            get(layer + "input_layernorm.weight", {hidden}),
            get(layer + "post_attention_layernorm.weight", {hidden}),
            get(layer + "pre_feedforward_layernorm.weight", {hidden}),
            get(layer + "post_feedforward_layernorm.weight", {hidden}),
        });
    }
    mx::eval(used);
    return tower;
}

array linear(const array &x, const array &weight) {
    // The on-disk layout is HF [out, in], including the square matrices.
    // Keep weights resident in BF16 but promote with the FP32 activations:
    // rounding the residual after every addition loses late-layer detail.
    return mx::matmul(x, mx::transpose(weight));
}

array patches(const image::Bitmap &bitmap) {
    const auto [w, h] = bitmap.size;
    const array rgba(reinterpret_cast<const uint8_t *>(bitmap.pixels.data()), {h, w, 4}, mx::uint8);
    const auto rgb = mx::slice(rgba, {0, 0, 0}, {h, w, 3});
    const auto grid = mx::reshape(rgb, {h / patch, patch, w / patch, patch, 3});
    const auto pixels = mx::reshape(mx::transpose(grid, {0, 2, 1, 3, 4}), {-1, channels});
    return mx::astype(pixels, mx::float32) / array(127.5f) - array(1.f);
}

struct Rotary {
    array cosine, sine;

    array apply(const array &x) const {
        // Each head has two independent axes, each with 18 pairs of channels.
        const auto halves = mx::split(mx::reshape(x, {-1, heads, 2, dim / 2}), 2, -1);
        const auto a = halves[0] * cosine - halves[1] * sine;
        const auto b = halves[1] * cosine + halves[0] * sine;
        return mx::reshape(mx::concatenate({a, b}, -1), x.shape());
    }
};

Rotary rotary(int rows, int cols) {
    std::vector<float> xy;
    xy.reserve(rows * cols * 2);
    for (int y = 0; y < rows; ++y)
        for (int x = 0; x < cols; ++x)
            xy.insert(xy.end(), {float(x), float(y)});
    constexpr int pairs = dim / 4;
    const auto freq = mx::power(array(100.f), mx::arange(pairs, mx::float32) / array(float(pairs)));
    const auto angles = array(xy.data(), {rows * cols, 1, 2, 1}) * (array(1.f) / freq);
    return {mx::cos(angles), mx::sin(angles)};
}

array attend(const array &x, const Block &block, const Rotary &rope) {
    const auto project = [&](const array &weight, const std::optional<array> &norm) {
        const auto raw = mx::reshape(linear(x, weight), {1, x.shape(0), heads, dim});
        const auto unit = mx::fast::rms_norm(raw, norm, eps);
        return mx::transpose(norm ? rope.apply(unit) : unit, {0, 2, 1, 3});
    };
    const auto q = project(block.q, block.q_norm);
    const auto k = project(block.k, block.k_norm);
    const auto v = project(block.v, std::nullopt);
    // Only real patches enter the graph. No padding mask or causal boundary.
    const auto seen = mx::fast::scaled_dot_product_attention(q, k, v, 1.f);
    return linear(mx::reshape(mx::transpose(seen, {0, 2, 1, 3}), x.shape()), block.o);
}

array feed_forward(const array &x, const Block &block) {
    using Arrays = std::vector<array>;
    static const auto gated = mx::compile([](const Arrays &in) -> Arrays {
        const auto &g = in[0];
        const auto t = mx::tanh(array(0.79788456f) * (g + array(0.044715f) * g * g * g));
        const auto gelu = array(0.5f) * g * (array(1.f) + t);
        return {gelu * in[1]};
    }, true);
    return linear(gated({linear(x, block.gate), linear(x, block.up)})[0], block.down);
}

array forward(const Tower &tower, const image::Bitmap &bitmap) {
    const int rows = bitmap.size.height / patch, cols = bitmap.size.width / patch;
    const auto xpos = mx::slice(tower.positions, {0, 0, 0}, {1, cols, hidden});
    const auto ypos = mx::slice(tower.positions, {1, 0, 0}, {2, rows, hidden});
    const auto pos = mx::astype(xpos, mx::float32) + mx::reshape(ypos, {rows, 1, hidden});
    array h = linear(patches(bitmap), tower.input) + mx::reshape(pos, {-1, hidden});
    const auto rope = rotary(rows, cols);
    for (const auto &block : tower.blocks) {
        auto x = attend(mx::fast::rms_norm(h, block.before_attn, eps), block, rope);
        h = h + mx::fast::rms_norm(x, block.after_attn, eps);
        x = feed_forward(mx::fast::rms_norm(h, block.before_mlp, eps), block);
        h = h + mx::fast::rms_norm(x, block.after_mlp, eps);
        mx::async_eval(h);
    }

    // Pool in spatial order, not groups of nine adjacent sequence entries.
    const auto grid = mx::reshape(h, {rows / pool, pool, cols / pool, pool, hidden});
    const auto pooled = mx::reshape(mx::mean(grid, {1, 3}), {-1, hidden});
    const auto scaled = pooled * array(std::sqrt(float(hidden)));
    const auto features = (scaled - tower.bias) * tower.scale;
    const auto normed = mx::fast::rms_norm(features, std::nullopt, eps);
    return linear(normed, tower.projection);
}

} // namespace

mlx::core::array encode(const std::string &weights_path, std::span<const uint8_t> compressed) {
    const auto bitmap = image::resize(image::decode(compressed));
    static Tower tower = load(weights_path);
    if (tower.path != weights_path)
        tower = load(weights_path);
    auto result = forward(tower, bitmap);
    mx::eval(result);
    return result;
}

} // namespace bisonvision
