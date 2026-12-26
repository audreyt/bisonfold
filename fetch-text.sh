#!/bin/bash
# Fetch the tokenizer, config and four group-64 MLX shards. No remote code.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p hf-port
cd hf-port
base=https://huggingface.co/pratikgx/bison-1-MLX-4bit/resolve/700f4816253e26a75d41c2d2ce3958bd82c7ee18
while read -r digest file; do
  if [[ -f $file ]]; then
    echo "$digest  $file" | shasum -a 256 -c -
    continue
  fi
  curl -q --fail --location --proto '=https' --proto-redir '=https' \
    --retry 4 --connect-timeout 30 --speed-limit 1024 --speed-time 60 \
    -C - -o "$file.part" "$base/$file"
  echo "$digest  $file.part" | shasum -a 256 -c -
  mv "$file.part" "$file"
done <<'FILES'
4c99f93c6f343b15a3cd01e1be9678843838510ddaa64abe84e8c525aa021968  config.json
cc8d3a0ce36466ccc1278bf987df5f71db1719b9ca6b4118264f45cb627bfe0f  tokenizer.json
552e82cb8f76ce14917a0ae9cbd611baeea1c195f46813c8fbbc4a8cba09d436  model-00001-of-00004.safetensors
c7f27341c47365326d4322cac31d7253679f9982e1f5867d25fc236dc8bce0e5  model-00002-of-00004.safetensors
777073eb16f121c218d17be746f2a8eeed0205829f99f73909765a8d886d2c96  model-00003-of-00004.safetensors
d361295f6c0da5553e6aa8b10c44187a699f389bd2299f761e5b11e81401cf08  model-00004-of-00004.safetensors
FILES
