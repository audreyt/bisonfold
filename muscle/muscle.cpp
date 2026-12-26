#include "muscle.h"
#include "images.h"

#include <mlx/compile.h>
#include <mlx/mlx.h>

#include <cmath>
#include <filesystem>
#include <limits>
#include <optional>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace mx = mlx::core;
using mx::array;
using Arrays = std::vector<array>;

namespace {

constexpr int kGroup = 64, kBits = 4;
constexpr float kEps = 1e-6f, kSoftcap = 30.0f;

struct Projection {
    array w, scales, biases;
    array operator()(const array &x) const {
        return mx::quantized_matmul(x, w, scales, biases, true, kGroup, kBits);
    }
};

struct LayerWeights {
    Projection q, k, o, gate, up, down;
    std::optional<Projection> v; // full-attention layers use the keys as values
    array q_norm, k_norm, before_attention, after_attention, before_mlp, after_mlp, scalar;
    int head_dim() const { return q_norm.shape(0); }
};

array cut(const array &x, int axis, int from, int to) {
    mx::Shape start(x.ndim(), 0), stop = x.shape();
    start[axis] = from;
    stop[axis] = to;
    return mx::slice(x, start, stop);
}

array join(const Arrays &parts, int axis) { return parts.size() == 1 ? parts[0] : mx::concatenate(parts, axis); }

array embeddings(const array &text, float scale, const ImageSequence *images) {
    array h = text * array(scale, text.dtype());
    if (images) {
        // The tower already projected these rows into the scaled embedding space.
        // Keep both boundary tokens and every row outside the validated spans.
        Arrays parts;
        int from = 0, first = int(images->offset) + 1;
        for (const auto &features : images->projected) {
            parts.push_back(cut(h, 0, from, first));
            parts.push_back(mx::astype(features, h.dtype()));
            from = first + features.shape(0);
            first = from + 2; // EOI, BOI
        }
        parts.push_back(cut(h, 0, from, h.shape(0)));
        h = join(parts, 0);
    }
    return mx::expand_dims(h, 0);
}

const auto &geglu() {
    static const auto fn = mx::compile(
        [](const Arrays &in) -> Arrays {
            const array &g = in[0];
            const auto c = [&](float v) { return array(v, g.dtype()); };
            const array t = mx::tanh(c(std::sqrt(2 / float(M_PI))) * (g + c(0.044715f) * mx::power(g, c(3))));
            return {c(0.5f) * g * (c(1) + t) * in[1]};
        },
        true);
    return fn;
}

} // namespace

struct bison_memory {
    std::vector<std::pair<array, array>> layers; // keys and values, already turned to their places
    size_t bytes = 0;
    uint32_t image_id = 0; // metadata only; never a token
};

struct bison_model {
    Projection embed;
    array norm, slots, full_freqs;
    float embed_scale;
    std::vector<LayerWeights> layers;
    std::unordered_map<uint32_t, bison_memory> states;

    array turn(const array &x, const LayerWeights &w, bool sliding, int place) const {
        if (sliding)
            return mx::fast::rope(x, w.head_dim(), false, 10000.0f, 1.0f, place);
        return mx::fast::rope(x, w.head_dim(), false, std::nullopt, 1.0f, place, full_freqs);
    }

    array turn_all(const array &x, const LayerWeights &w, bool sliding, const bison_pass &p) const {
        Arrays parts;
        for (const auto &t : p.turns) {
            parts.push_back(turn(cut(x, 2, t.row, t.row + t.rows), w, sliding, t.place));
        }
        return join(parts, 2);
    }

    std::pair<array, bison_memory> run(const bison_pass &p, const bison_memory *known) const {
        if (p.beats.size() != layers.size())
            throw std::invalid_argument("the pass has another number of layers than the model");
        const int rows = int(p.ids.size()), state = known ? 0 : int(p.turns[0].rows);
        const array ids(p.ids.data(), {rows}, mx::int32);
        array h = mx::dequantize(mx::take(embed.w, ids, 0), mx::take(embed.scales, ids, 0),
                                 mx::take(embed.biases, ids, 0), kGroup, kBits);
        h = embeddings(h, embed_scale, known ? nullptr : p.images);
        const array reads(p.reads.data(), {int(p.reads.size())}, mx::uint32);
        bison_memory memory;

        for (size_t i = 0; i < layers.size(); i++) {
            const auto &w = layers[i];
            const bool sliding = p.beats[i] & BISON_SLIDING, answers = p.beats[i] & BISON_ANSWERS;
            const int d = w.head_dim();
            const auto heads = [&](const array &x) {
                return mx::reshape(x, {1, x.shape(1), x.shape(2) / d, d});
            };
            const auto by_head = [](const array &x) { return mx::transpose(x, {0, 2, 1, 3}); };

            array x = mx::fast::rms_norm(h, w.before_attention, kEps);
            const array raw = heads(w.k(x));
            const array keys = turn_all(by_head(mx::fast::rms_norm(raw, w.k_norm, kEps)), w, sliding, p);
            const array values = by_head(mx::fast::rms_norm(w.v ? heads((*w.v)(x)) : raw, std::nullopt, kEps));
            if (!known) {
                const int from = sliding ? state - int(p.kept) : 0;
                memory.layers.emplace_back(cut(keys, 2, from, state), cut(values, 2, from, state));
            }
            const auto &far = known ? known->layers[i] : memory.layers[i];

            array q = turn_all(by_head(mx::fast::rms_norm(heads(w.q(x)), w.q_norm, kEps)), w, sliding, p);
            const auto &looks = sliding ? p.sliding : p.full;
            Arrays seen;
            size_t read = 0;
            for (const auto &l : looks) {
                const int end = l.row + l.rows;
                int first = l.row;
                if (answers) { // only the read rows, which are the last of their looks
                    if (read == p.reads.size() || p.reads[read] >= uint32_t(end))
                        continue;
                    if (p.reads[read++] != uint32_t(end - 1))
                        throw std::invalid_argument("a reading is not the last row of its look");
                    first = end - 1;
                }
                const auto view = [&](const array &pass, const array &remembered) {
                    if (l.far == 0)
                        return cut(pass, 2, l.near_row, end);
                    if (!known && int(l.near_row) == state) // side by side in this pass
                        return cut(pass, 2, state - int(l.far), end);
                    const int n = remembered.shape(2);
                    return mx::concatenate({cut(remembered, 2, n - int(l.far), n), cut(pass, 2, l.near_row, end)}, 2);
                };
                const array k = view(keys, far.first), v = view(values, far.second);
                const int band = l.band && k.shape(2) > int(l.band) ? int(l.band) : -1;
                seen.push_back(mx::fast::scaled_dot_product_attention(cut(q, 2, first, end), k, v, 1.0f, band,
                                                                      l.band && end - first > 1 ? "causal" : ""));
            }
            if (answers)
                h = mx::take(h, reads, 1);
            array out = by_head(join(seen, 2));
            out = w.o(mx::reshape(out, {1, out.shape(1), -1}));
            h = h + mx::fast::rms_norm(out, w.after_attention, kEps);

            x = mx::fast::rms_norm(h, w.before_mlp, kEps);
            x = w.down(geglu()({w.gate(x), w.up(x)})[0]);
            h = (h + mx::fast::rms_norm(x, w.after_mlp, kEps)) * w.scalar;
            if (i % 10 == 0)
                mx::async_eval(h); // the GPU starts while the rest of the graph is built
        }
        h = mx::astype(mx::squeeze(mx::fast::rms_norm(h, norm, kEps), 0), mx::float32);
        const array cap(kSoftcap);
        return {mx::tanh(mx::matmul(h, slots) / cap) * cap, std::move(memory)};
    }
};

Engine::Engine(const std::string &dir, const std::vector<int32_t> &slots, uint32_t room) {
    std::unordered_map<std::string, array> all;
    for (const auto &f : std::filesystem::directory_iterator(dir))
        if (f.path().extension() == ".safetensors")
            for (auto &[name, value] : mx::load_safetensors(f.path().string()).first)
                all.insert_or_assign(name, value);
    std::string root = "language_model.model.";
    if (!all.count(root + "norm.weight"))
        root = "model.language_model.";
    const auto get = [&](const std::string &name) -> array {
        const auto it = all.find(root + name);
        if (it == all.end())
            throw std::runtime_error("no weight " + root + name + " in " + dir);
        return it->second;
    };
    const auto projection = [&](const std::string &name) {
        return Projection{get(name + ".weight"), get(name + ".scales"), get(name + ".biases")};
    };
    const Projection embed = projection("embed_tokens");
    const int width = embed.scales.shape(1) * kGroup;

    const int turned = 128, half = 256; // full attention turns a quarter of 512 dimensions
    std::vector<float> freqs(half, std::numeric_limits<float>::infinity());
    for (int i = 0; i < turned / 2; i++)
        freqs[i] = std::pow(1000000.0, 2.0 * i / (2 * half));

    const array ids(slots.data(), {int(slots.size())}, mx::int32);
    const array rows = mx::dequantize(mx::take(embed.w, ids, 0), mx::take(embed.scales, ids, 0),
                                      mx::take(embed.biases, ids, 0), kGroup, kBits);
    model = std::make_unique<bison_model>(embed, get("norm.weight"),
        mx::contiguous(mx::transpose(mx::astype(rows, mx::float32))),
        array(freqs.data(), {half}, mx::float32), std::sqrt(float(width)));
    auto &m = model;
    std::vector<array> used{embed.w, embed.scales, embed.biases, m->norm, m->slots, m->full_freqs};
    for (int i = 0; all.count(root + "layers." + std::to_string(i) + ".self_attn.q_proj.weight"); i++) {
        const std::string l = "layers." + std::to_string(i) + ".", a = l + "self_attn.";
        std::optional<Projection> v;
        if (all.count(root + a + "v_proj.weight"))
            v = projection(a + "v_proj");
        m->layers.push_back(LayerWeights{
            projection(a + "q_proj"), projection(a + "k_proj"), projection(a + "o_proj"), projection(l + "mlp.gate_proj"),
            projection(l + "mlp.up_proj"), projection(l + "mlp.down_proj"), v, get(a + "q_norm.weight"),
            get(a + "k_norm.weight"), get(l + "input_layernorm.weight"), get(l + "post_attention_layernorm.weight"),
            get(l + "pre_feedforward_layernorm.weight"), get(l + "post_feedforward_layernorm.weight"),
            get(l + "layer_scalar")});
        const auto &w = m->layers.back();
        for (const Projection *p : {&w.q, &w.k, &w.o, &w.gate, &w.up, &w.down})
            used.insert(used.end(), {p->w, p->scales, p->biases});
        if (w.v)
            used.insert(used.end(), {w.v->w, w.v->scales, w.v->biases});
        used.insert(used.end(), {w.q_norm, w.k_norm, w.before_attention, w.after_attention, w.before_mlp, w.after_mlp,
                                 w.scalar});
    }
    mx::eval(used);
    all.clear();
    mx::clear_cache();
    mx::set_cache_limit(size_t(4) << 30);
    mx::set_wired_limit(mx::get_active_memory() + (size_t(room) << 30) + (size_t(4) << 30));
}

Engine::~Engine() = default;

Reading Engine::run(const bison_pass &pass, uint32_t key, bool known) {
    const auto *prior = known ? &model->states.at(key) : nullptr;
    const uint32_t image_id = pass.images ? pass.images->id : 0;
    if (prior && prior->image_id != image_id)
        throw std::invalid_argument("state belongs to another image sequence");
    auto [out, memory] = model->run(pass, prior);
    memory.image_id = image_id;
    Arrays wanted{out};
    for (auto &[k, v] : memory.layers) {
        k = mx::contiguous(k);
        v = mx::contiguous(v);
        memory.bytes += k.nbytes() + v.nbytes();
        wanted.insert(wanted.end(), {k, v});
    }
    mx::eval(wanted);
    if (out.size() != pass.reads.size() * BISON_SLOTS)
        throw std::runtime_error("unexpected readout size");
    const float *begin = out.data<float>();
    Reading result{prior ? prior->bytes : memory.bytes, {begin, begin + out.size()}};
    if (!prior && !model->states.try_emplace(key, std::move(memory)).second)
        throw std::runtime_error("state key already held");
    return result;
}

void Engine::forget(uint32_t key) { model->states.erase(key); }
