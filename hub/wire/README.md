# Byte framing and UTF-8 in Bend

Import `wire.bend` for the implementation (Base only). Run
`bend package.bend --verdict` on Bend 2.0.41 for all 24 laws. Proofs
import the Boolean module from bend-mathlib 0.8.2.0 by content hash.

```bend
import Base
import ./wire.bend as W

def main() -> W.Flow:
  W.flow_on(W.in_body([65], 2n, Nil{}), [66, 67])
```

The result `Whole{[66, 65], [67]}` keeps consumed bytes in reverse order
and the remainder in arrival order. Start a header with `W.in_head(bytes,
4n, Nil{})` and continue either kind of partial read with `W.flow_on`.
Use `W.text_of` on bytes in arrival order; it rejects invalid or incomplete
UTF-8. `W.size(text, 0n)` counts bytes, not characters.

`wire_laws.bend` states the exact properties, including first CRLF-CRLF
termination, byte conservation, packet independence and decoding the
UTF-8 encoding of any string of Unicode scalars. The proof does not claim
that every malformed stream is rejected. Only supply byte values 0–255.
Use the framing primitives independently of the example HTTP policy:
`route` and `order` recognize a fixed set of local service paths. This is
not a full HTTP stack or a parser for use at an untrusted proxy boundary.
Callers must enforce their own resource bounds and header policies.
