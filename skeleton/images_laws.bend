# The worker assigns nonzero IDs by comparing complete, ordered inputs.
# These guarantees begin at that interface, not at the image decoder.
import Base
import ./images.bend as I
import ./session.bend as S
import ./protocol.bend as Q
import ./prompt.bend as P
import ./json.bend as J

law distinct_images_do_not_share:
  for +a: U32
  for +b: U32
  for +xs: List<&2, U32>
  for +ys: List<&2, U32>
  for different: {U32.is_eq(a, b) == False{} : Bool}
  {S.same(I.signature(a, xs), I.signature(b, ys), True{}) == False{} : Bool}

law pictures_use_visual_pass:
  for +id: U32
  for nonzero: {U32.is_eq(id, 0) == False{} : Bool}
  {I.operation(id) == 5 : U32}

def width(ns: List<&2, U32>) -> Nat:
  match ns:
    case Nil{}:
      0n
    case n <> tail:
      2n+Nat.add(U32.to_nat(n), width(tail))

law image_prefix_preserves_text:
  for +ns: List<&2, U32>
  for +tokens: List<&2, U32>
  {List.drop(&2, U32, I.insert(ns, tokens), width(ns)) == tokens : List<&2, U32>}

law image_count_is_reported:
  for +asks: List<&2, P.Ask>
  for +rows: List<&2, List<&2, Nat>>
  for +places: Nat
  for +tokens: Nat
  for +render: Nat
  for +forward: Nat
  for +known: Bool
  for +n: Nat
  {P.get(P.get(body(Q.report(asks, rows, places, tokens, render, forward, known, n)), "usage"), "image_count") == J.JNumber{Nat.show(n)} : J.Json}

def body(reply: Q.Reply) -> J.Json:
  match reply:
    case Q.Says{_, value}:
      value
