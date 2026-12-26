// One private stream, one model, all MLX operations on the opening thread.
#include "muscle.h"
#include "images.h"

#include <algorithm>
#include <bit>
#include <cerrno>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <span>
#include <stdexcept>
#include <thread>
#include <unistd.h>

namespace {
using Words = std::vector<uint32_t>;
constexpr int channel = 3;
constexpr uint32_t limit = 64 << 20;
static_assert(std::endian::native == std::endian::little);

void receive(void *dst, size_t bytes) {
    auto *at = static_cast<char *>(dst);
    while (bytes) {
        ssize_t n = read(channel, at, bytes);
        if (n < 0 && errno == EINTR)
            continue;
        if (n <= 0)
            throw std::runtime_error("incomplete request");
        bytes -= n;
        at += n;
    }
}

void discard(size_t bytes) {
    char buffer[16384];
    while (bytes) {
        size_t n = std::min(bytes, sizeof buffer);
        receive(buffer, n);
        bytes -= n;
    }
}

void send(const Words &frame) {
    auto data = std::as_bytes(std::span(frame));
    while (!data.empty()) {
        ssize_t n = write(channel, data.data(), data.size());
        if (n < 0 && errno == EINTR)
            continue;
        if (n <= 0)
            throw std::runtime_error("cannot write reply");
        data = data.subspan(n);
    }
}

// Read the counted parts of session.score, never the layout of C++ objects.
struct Reader {
    std::span<const uint32_t> rest;

    uint32_t take() {
        if (rest.empty())
            throw std::runtime_error("short score");
        auto first = rest.front();
        rest = rest.subspan(1);
        return first;
    }

    uint32_t count(unsigned fields) {
        auto n = take();
        if (n == 0 || n > rest.size() / fields)
            throw std::runtime_error("invalid part length");
        return n;
    }

    Words list() {
        auto n = count(1);
        auto part = rest.first(n);
        rest = rest.subspan(n);
        return {part.begin(), part.end()};
    }

    std::vector<bison_look> looks() {
        std::vector<bison_look> result;
        for (auto n = count(5); n; --n)
            result.push_back({take(), take(), take(), take(), take()});
        return result;
    }
};

Words run(Engine &engine, Reader r, const ImageSequence *images) {
    uint32_t key = r.take(), known = r.take();
    bison_pass pass;
    pass.images = images;
    auto rows = r.count(1);
    pass.ids.reserve(rows);
    for (unsigned i = 0; i < rows; ++i)
        pass.ids.push_back(r.take());
    pass.kept = r.take();
    auto wide = r.take();
    pass.beats = r.list();
    for (auto n = r.count(3); n; --n)
        pass.turns.push_back({r.take(), r.take(), r.take()});
    pass.full = r.looks();
    pass.sliding = r.looks();
    pass.reads = r.list();
    if (!r.rest.empty() || known > 1 || wide == 0 || wide > BISON_SLOTS ||
        pass.reads.size() > (limit / 4 - 4) / wide)
        throw std::runtime_error("invalid score");
    if (images && !known)
        images->validate(pass);

    // Allocate before the engine commits a new state. A failed allocation
    // must not leave a key on the worker that Bend thinks is still free.
    Words answer(5 + pass.reads.size() * wide);
    using namespace std::chrono;
    const auto start = steady_clock::now();
    const auto result = engine.run(pass, key, known);
    const uint64_t us = duration_cast<microseconds>(steady_clock::now() - start).count();
    answer[0] = uint32_t(answer.size() - 1);
    answer[1] = uint32_t(result.bytes);
    answer[2] = uint32_t(result.bytes >> 32);
    answer[3] = uint32_t(us);
    answer[4] = uint32_t(us >> 32);
    auto dest = answer.begin() + 5;
    for (size_t i = 0; i < result.logits.size(); i += BISON_SLOTS)
        for (unsigned j = 0; j < wide; ++j)
            *dest++ = std::bit_cast<uint32_t>(result.logits[i + j]);
    return answer;
}

void serve() {
    uint32_t header[2];
    receive(header, sizeof header);
    constexpr size_t setup = (1 + BISON_SLOTS) * sizeof(uint32_t);
    if (header[0] != 1 || header[1] <= setup || header[1] > limit)
        throw std::runtime_error("invalid open");
    uint32_t room;
    std::vector<int32_t> slots(BISON_SLOTS);
    std::string dir(header[1] - setup, '\0');
    receive(&room, sizeof room);
    receive(slots.data(), slots.size() * sizeof(int32_t));
    receive(dir.data(), dir.size());
    Engine engine(dir, slots, room);
    send({0});

    ImageCache images;
    Words data;
    for (;;) {
        receive(header, sizeof header);
        const auto [op, bytes] = header;
        // Image data URLs are bytes, not words. Reject oversized frames
        // without losing our place in the stream or retaining a pending pass.
        if ((op == 4 && bytes > (12u << 20)) ||
            (op == 5 && (bytes == 0 || bytes % 4 || bytes > limit))) {
            images.clear();
            discard(bytes);
            send({UINT32_MAX});
            continue;
        }
        if (op == 4) {
            std::string body(bytes, '\0');
            receive(body.data(), bytes);
            Words reply;
            try {
                reply = images.prepare(dir, body);
            } catch (const std::invalid_argument &) {
                images.clear();
                reply = {UINT32_MAX};
            } catch (const std::exception &) {
                // The decoder rejects bad input with invalid_argument. Loading
                // or evaluating the tower can fail even when the file exists.
                images.clear();
                std::fprintf(stderr, "muscle: vision unavailable\n");
                reply = {1, 0};
            }
            send(reply);
            continue;
        }
        if (bytes == 0 || bytes % 4 || bytes > limit)
            throw std::runtime_error("invalid frame size");
        data.resize(bytes / 4);
        receive(data.data(), bytes);
        if (op == 3 && data.size() == 1) {
            engine.forget(data.front());
            send({0});
        } else if (op == 2 || op == 5) {
            Words reply;
            try {
                reply = run(engine, Reader{data}, op == 5 ? images.consume() : nullptr);
            } catch (const std::exception &e) {
                std::fprintf(stderr, "muscle: pass failed: %.512s\n", e.what());
                reply = {UINT32_MAX};
            }
            send(reply);
        } else {
            throw std::runtime_error("unknown operation");
        }
    }
}
} // namespace

int main() {
    // If the supervisor itself crashes, don't wait for a GPU operation.
    std::thread([] {
        char byte;
        while (read(STDIN_FILENO, &byte, 1) < 0 && errno == EINTR) {}
        std::_Exit(0);
    }).detach();
    try {
        serve();
    } catch (const std::exception &e) {
        std::fprintf(stderr, "muscle: %.512s\n", e.what());
        return 1;
    }
}
