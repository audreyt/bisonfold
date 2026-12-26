# JSON round trips in Bend

Import `json.bend` for the codec. It depends only on Base. Check the
implementation and all 20 laws together with `bend package.bend --verdict`
on Bend 2.0.41. The proofs import the Boolean and equality modules from
bend-mathlib 0.8.2.0 by content hash.

```bend
import Base
import ./json.bend as J

def main() -> Maybe<&2, J.Json>:
  J.parse(J.write(J.JList{J.JItem{J.JNumber{"1.50"}, J.JEnd{}}}, ""))
```

`J.write(x, rest)` prepends compact JSON to `rest`. `J.parse(text)` returns
`None{}` on failure. `J.run(chunk, state)` accepts partial input; the
`reading_goes_on` law proves that splitting a string at any character
boundary leaves the final state unchanged.

Read `what_is_written_is_read` and `fine` in `json_laws.bend` for the
exact domain. Internal list and field nodes are not standalone values.
Number spellings must follow the parser's number grammar. Text and keys
must not contain surrogate code points. A decoded unpaired surrogate escape
is replaced with U+FFFD. This is a theorem about `String` values, not byte
encoding, full RFC conformance, canonicalization, or `pretty`. Object fields
retain their order and multiplicity. Apply a separate duplicate-key policy
before using a parsed object as a map.
