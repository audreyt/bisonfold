# BisonFold

Plan a single prefill with independent questions over a shared state.
Use `kernel.bend` for the planner and `session.bend` for its token, cache
and logit-row helpers. Both implementations need only Bend's Base.

```bend
import Base
import ./kernel.bend as K

def main() -> K.Verdict:
  K.decide(K.Can{1023n, 1023n, 131072n}, False{}, 300n, [14n, 19n])
```

This asks for a fresh 300-token prefix followed by two questions. In
`Can{reach, piece, most}`, `reach` and `piece` are one less than the
window size and chunk size. `most` counts the prefix and all questions.
`Run{pass}` describes positions, full and sliding attention, readout rows
and the retained window. `Refuse` reports missing, empty or oversized input.
For a cached prefix, use `True{}` only if its keys and values are available.
Key reuse requires identical evidence, including any image inputs.

Check `bend package.bend --verdict` with Bend 2.0.41. `LAWS.bend` has
28 planner and readout laws. `session_laws.bend` has 42 more about cache
consistency, plan serialization and token and logit alignment. Proofs
import `bool` and `equal` from bend-mathlib 0.8.2.0 by content hash.
These are not proofs about model accuracy, GPU execution or a host's IO.
The full macOS server is at https://github.com/audreyt/bisonfold.
