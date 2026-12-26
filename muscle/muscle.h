// The arithmetic of bison-1. It carries out one pass as the kernel laid it out
// (skeleton/kernel.bend) and makes no decision of its own.
#pragma once
#include <cstdint>
#include <memory>
#include <string>
#include <vector>

struct bison_look {
    uint32_t row, rows, near_row, far, band;
};

struct bison_turn {
    uint32_t row, rows, place;
};

enum { BISON_SLIDING = 1, BISON_ANSWERS = 2, BISON_SLOTS = 256 };

struct ImageSequence;

struct bison_pass {
    std::vector<int32_t> ids;
    std::vector<uint32_t> beats; // one for each layer: BISON_SLIDING | BISON_ANSWERS
    std::vector<bison_turn> turns;
    std::vector<bison_look> full, sliding;
    std::vector<uint32_t> reads;
    uint32_t kept; // tokens of the state that sliding layers remember
    const ImageSequence *images = nullptr; // borrowed for this pass only
};

struct Reading {
    uint64_t bytes;
    std::vector<float> logits;
};

struct bison_model;
class Engine {
    std::unique_ptr<bison_model> model;
public:
    Engine(const std::string &dir, const std::vector<int32_t> &slots, uint32_t room);
    ~Engine();
    Reading run(const bison_pass &pass, uint32_t key, bool known);
    void forget(uint32_t key);
};
