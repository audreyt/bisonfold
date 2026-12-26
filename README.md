# BisonFold

Ask several questions about the same text or images in one model pass on an Apple silicon Mac. BisonFold runs [Baseten's Bison-1](https://huggingface.co/baselabs/bison-1) locally. It scores options, not generated text.

The first request computes the shared state. Follow-up questions can reuse it. Within a batch, each question attends to the state and its own tokens, not to the other questions. The Bend planner, cache and message formats come with [machine-checked laws](skeleton/PROOF.bend).

## Run

Tested on macOS 27, Apple silicon, with [Bend 2.0.41](https://bend-lang.com/), Xcode Command Line Tools, Rust with edition 2024 support, Python 3.13 and [uv](https://docs.astral.sh/uv/). Allow about 18 GB on disk for model files, plus build space and ample unified memory for weights, activations and cache.

```sh
uv venv --python 3.13 .venv
uv pip install mlx==0.33.0
./build.sh
bash fetch-text.sh
.venv/bin/python fetch-vision.py
build/bison --model "$PWD/hf-port" --port 11538
```

The text download uses the [4-bit MLX conversion](https://huggingface.co/pratikgx/bison-1-MLX-4bit). The optional vision download extracts only the original vision tower and projector from the official checkpoint using HTTP range requests. Both scripts pin revisions and check SHA-256. No model files or third-party runtime code are bundled.

The server listens only on `127.0.0.1`. It has no authentication. Keep it on a trusted machine, not behind a public proxy. `--state-memory-gb` sets the KV cache budget in GiB (default 8). `--max-tokens` defaults to 131072 across the shared prefix and question branches. The practical limit depends on available memory.

## Ask

```sh
curl -fsS http://127.0.0.1:11538/v1/systemone \
  -H 'Content-Type: application/json' \
  -d '{"state":"I was charged twice. Please refund one charge.",
       "questions":{
         "refund":{"type":"noul","instructions":"Is a refund requested?"},
         "team":{"type":"choice","instructions":"Which team should respond?",
                 "criteria":{"billing":"Charges and refunds","technical":"App faults"}}
       }}'
```

`noul` returns the probability of yes. `choice` returns an option and probabilities. `score` takes an ordered array of levels in `criteria` and returns the expected zero-based level. Pass 1–64 named questions; choices and levels allow 1–256 entries. `state` may be a string, array or object. Keep its serialization stable: numbers retain their spelling. `timing.state_cached` reports a KV hit.

### Images

Add `images` beside `state` and `questions`. Supply up to four ordered PNG, JPEG or WebP data URLs or objects with `mediaType` and `base64`. File paths and remote URLs are not accepted by the server. This example uses macOS `base64` and `jq`:

```sh
base64 -i photo.png | jq -Rs '{
  state:"Inspect the picture.",
  images:[{mediaType:"image/png",base64:gsub("\\s";"")}],
  questions:{outdoors:{type:"noul",instructions:"Is the scene outdoors?"}}
}' | curl -fsS -H 'Content-Type: application/json' --data-binary @- \
  http://127.0.0.1:11538/v1/systemone
```

Images go directly through the 27-layer vision tower and are projected into the text model. There is no captioning step or external image service. Limits: 4 MiB per compressed image, 8 MiB total, 16 MiB per JSON request, 16,384 pixels per side and 32 megapixels per image. Only the first frame is read. Each image contributes up to 560 visual tokens plus delimiters. `usage.image_count` acknowledges the images. A missing vision checkpoint fails the image request rather than returning a text-only answer. If your files are elsewhere set `BISON_VISION_WEIGHTS` to the extracted file; by default it is `vision/vision.safetensors` beside the model directory.

The worker retains the most recent ordered image sequence and its projections in memory. Replacing or reordering images changes the cache identity. Time the entire request when benchmarking vision: `forward_ms` measures the language-model pass, not image preparation.

## Verify

```sh
bend skeleton/PROOF.bend --verdict
bend skeleton/main.bend --verdict
bash skeleton/check.sh
bend hub/check_release.bend --verdict
```

`check.sh` checks both entries, negates each of the 159 conclusions separately, then injects 16 well-typed implementation faults into temporary copies. The laws cover attention plans, cache accounting, token alignment, typed answers, JSON round trips, UTF-8, framing, image identity and softmax structure. They use the Boolean and equality modules of `bend-mathlib` by content hash.

The Bend server uses only Base IO, with no custom FFI. A small macOS launcher connects it to a Rust tokenizer and a C++ MLX worker over private socket pairs. The proofs do **not** certify the compiler, OS, worker implementations, image preprocessing, floating-point accuracy, model calibration or correctness of individual decisions.

With the server running, use these checks (the image test needs the vision checkpoint):

```sh
.venv/bin/python bench/http_check.py
.venv/bin/python bench/wire_check.py
bash bench/images.sh
.venv/bin/python bench/sweep.py
```

`bench/compare.sh` compares two compatible servers on different ports with identical text requests. The HTTP implementation is a small local adapter, not a general HTTP server.

## Use the planner without MLX

```bend
import Base
import bisonfold-core@0.1.0.0/kernel.bend as K

def main() -> K.Verdict:
  K.decide(K.Can{1023n, 1023n, 131072n}, False{}, 300n, [14n, 19n])
```

The separate [BendHub](https://hub.bend-lang.com/packages) packages are `bisonfold-core@0.1.0.0` (70 laws), `bend-json-roundtrip@0.1.0.0` (20) and `bend-wire-framing@0.1.0.0` (24). `hub/check_release.bend` checks all three published packages together.

## License

Original BisonFold source in this repository: [CC0 1.0 Universal](LICENSE). The BendHub packages are also offered under MIT-0. External dependencies, model weights and tokenizer data retain their own terms. See [Baseten's license](https://huggingface.co/baselabs/bison-1/blob/main/LICENSE) and [notice](https://huggingface.co/baselabs/bison-1/blob/main/NOTICE) for the model and its Gemma base. This is an independent runtime, not an official Baseten release.
