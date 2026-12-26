#!/usr/bin/env bash
# Keep the launcher, native Bend server and two workers beside each other.
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
out=${BISON_BUILD_DIR-"$root/build"}
case "$out" in
  /*) ;;
  *) echo 'BISON_BUILD_DIR must be an absolute path' >&2; exit 2 ;;
esac
mlx=${MLX_DIR:-$root/.venv/lib/python3.13/site-packages/mlx}
# Build for this Mac; the local MLX may require a newer OS than the model port.
export BEND_NO_TELEMETRY=1
SDKROOT=$(xcrun --show-sdk-path)
export SDKROOT
mkdir -p "$out"
(cd words && cargo build --locked --release --quiet --target-dir "$out/words")
install -m 755 "$out/words/release/words" "$out/bison-words"
clang++ -std=c++20 -O3 -Wall -Wextra -isystem "$mlx/include" muscle/muscle.cpp muscle/worker.cpp \
  muscle/vision.cpp muscle/images.cpp -framework CoreFoundation -framework CoreGraphics -framework ImageIO \
  -L"$mlx/lib" -lmlx -Wl,-rpath,"$mlx/lib" -o "$out/bison-muscle"
(cd skeleton && "${BEND:-$HOME/.bend/bin/bend}" main.bend -o "$out/bison-bend")
clang++ -std=c++20 -O3 -Wall -Wextra launcher.cpp -o "$out/bison"
ls -l "$out"/bison{,-bend,-words,-muscle}
