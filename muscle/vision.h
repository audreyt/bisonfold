#pragma once

#include <mlx/mlx.h>

#include <cstdint>
#include <span>
#include <string>

namespace bisonvision {

// Call on the MLX thread. Replace rows *after* scaling the text embeddings.
// Returns evaluated [soft tokens, 5376] features, without boundary tokens.
mlx::core::array encode(const std::string &weights_path, std::span<const uint8_t> compressed);

} // namespace bisonvision
