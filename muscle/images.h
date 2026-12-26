#pragma once
#include <mlx/array.h>

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

struct bison_pass;

struct ImageSequence {
    uint32_t id = 0, offset = 0;
    std::vector<mlx::core::array> projected;

    void validate(const bison_pass &pass) const;
};

// Only the latest op4 can supply an op5. Consuming it keeps the projections
// available for comparison and reuse by the next op4.
class ImageCache {
    uint32_t issued = 0;
    std::vector<std::vector<uint8_t>> compressed;
    ImageSequence last;
    bool pending = false;
public:
    std::vector<uint32_t> prepare(const std::string &dir, std::string_view body);
    const ImageSequence *consume();
    void clear();
};
