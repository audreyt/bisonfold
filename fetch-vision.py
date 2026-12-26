#!/usr/bin/env python3
# /// script
# requires-python = ">=3.9"
# dependencies = []
# ///
# ─── How to run ───
# python3 fetch-vision.py

"""Extract only Bison's original HF vision tensors for local use."""

from __future__ import annotations

import hashlib
import json
import time
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from http import HTTPStatus
from http.client import HTTPException, HTTPResponse, IncompleteRead
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Final, TypedDict
from urllib.request import Request, urlopen

REVISION: Final = "c76ff8c168309eb0587812920dabfe090a030d0e"
BASE: Final = f"https://huggingface.co/baselabs/bison-1/resolve/{REVISION}"
OUTPUT: Final = Path(__file__).resolve().parent / "vision" / "vision.safetensors"
SIZE: Final = 1_151_536_456
SHA256: Final = "1b79a67689c2419cd1f1b3df8119b5fee0ebf9eb40a240da13136c43b28c043c"
CHUNK: Final = 16 << 20

# Total shard size, JSON header length, SHA-256 of the original JSON bytes.
SHARDS: Final = (
    (
        49_989_076_892,
        83_256,
        "7c04f63045e06eed29ef4c94e0ffa4b7d1d8807513273bc065889fbdbe88b5cc",
    ),
    (
        15_375_833_844,
        77_424,
        "ab638f13a4accf54a8793c0cc8319f7f38ce42c7a5ca887ecc82a7ecd2b62565",
    ),
)


class Tensor(TypedDict):
    dtype: str
    shape: list[int]
    data_offsets: list[int]


open_http: Callable[[Request, None, int], HTTPResponse] = urlopen
decode_header: Callable[[bytes], dict[str, Tensor]] = json.loads


def fetch(shard: int, start: int, stop: int) -> bytes:
    """Read exactly [start, stop); reject a full response before reading its body."""
    url = f"{BASE}/model-{shard:05d}-of-00002.safetensors"
    span = f"{start}-{stop - 1}"
    request = Request(url, headers={"Range": f"bytes={span}"})
    delays = iter((1, 2, 4))
    while True:
        try:
            with open_http(request, None, 90) as response:
                expected = f"bytes {span}/{SHARDS[shard - 1][0]}"
                if (
                    response.status != HTTPStatus.PARTIAL_CONTENT
                    or response.getheader("Content-Range") != expected
                ):
                    raise SystemExit(f"Expected HTTP 206 for shard {shard}, {expected}")
                data = response.read(stop - start + 1)
                if len(data) != stop - start:
                    raise IncompleteRead(data, stop - start)
                return data
        except (OSError, HTTPException) as error:
            delay = next(delays, None)
            if delay is None:
                reason = getattr(error, "code", type(error).__name__)
                raise SystemExit(f"Shard {shard}, bytes {span}: {reason}") from None
            time.sleep(delay)


def extract(path: Path) -> None:
    """Rebase offsets in source order; copy each shard's contiguous span verbatim."""
    tensors: dict[str, Tensor] = {}
    chunks: list[tuple[int, int, int]] = []
    offset = 0
    for shard, (_, length, digest) in enumerate(SHARDS, 1):
        base = length + 8
        header = fetch(shard, 0, base)
        if (
            int.from_bytes(header[:8], "little") != length
            or hashlib.sha256(header[8:]).hexdigest() != digest
        ):
            raise SystemExit(f"Unexpected header in shard {shard}")
        source = decode_header(header[8:])
        selected = sorted(
            (info["data_offsets"][0], info["data_offsets"][1], name)
            for name, info in source.items()
            if name.startswith(("model.vision_tower.", "model.embed_vision."))
        )
        first = end = selected[0][0]
        for start, stop, name in selected:
            if start != end:
                raise SystemExit(f"Noncontiguous vision data in shard {shard}")
            end = stop
            tensors[name] = source[name]
            tensors[name]["data_offsets"] = [offset, offset + stop - start]
            offset += stop - start
        for pos in range(base + first, base + end, CHUNK):
            chunks.append((shard, pos, min(pos + CHUNK, base + end)))

    packed = json.dumps(tensors, sort_keys=True, separators=(",", ":")).encode()
    packed += b" " * (-len(packed) % 8)
    if len(tensors) != 356 or 8 + len(packed) + offset != SIZE:
        raise SystemExit("Unexpected vision tensor count or size")
    with path.open("wb") as out, ThreadPoolExecutor(4) as pool:
        _ = out.write(len(packed).to_bytes(8, "little"))
        _ = out.write(packed)
        for i in range(0, len(chunks), 4):
            batch = [pool.submit(fetch, *chunk) for chunk in chunks[i : i + 4]]
            for part in batch:
                _ = out.write(part.result(timeout=600))


def verified(path: Path) -> bool:
    if not path.is_file() or path.stat().st_size != SIZE:
        return False
    digest = hashlib.sha256()
    with path.open("rb") as src:
        while block := src.read(1 << 20):
            digest.update(block)
    return digest.hexdigest() == SHA256


def main() -> None:
    if not verified(OUTPUT):
        OUTPUT.parent.mkdir(exist_ok=True)
        with TemporaryDirectory(dir=OUTPUT.parent) as temp:
            staged = Path(temp) / OUTPUT.name
            extract(staged)
            if not verified(staged):
                raise SystemExit("Vision weights failed size or SHA-256 verification")
            _ = staged.replace(OUTPUT)
    print(f"vision/{OUTPUT.name}: {SIZE} bytes, SHA256 {SHA256}")


if __name__ == "__main__":
    main()
