import Base
import ./images.bend as I
import ./images_laws.bend as L
import ./session.bend as S

def mismatch(xs: List<&2, U32>, ys: List<&2, U32>) -> {S.same(xs, ys, False{}) == False{} : Bool}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} _ <> _:
      {==}
    case _ <> _ Nil{}:
      {==}
    case _ <> _ _ <> _:
      {==}

def L.distinct_images_do_not_share(a, b, xs, ys, different):
  %Equal.sym(Bool, U32.is_eq(a, b), False{}, different) : {S.same(xs, ys, _) == False{} : Bool}
  mismatch(xs, ys)

def L.pictures_use_visual_pass(id, nonzero):
  %Equal.sym(Bool, U32.is_eq(id, 0), False{}, nonzero) : {Bool.pick(U32, _, 2, 5) == 5 : U32}
  {==}

def skip(n: Nat, -xs: List<&2, U32>, -k: Nat) ->
  {List.drop(&2, U32, List.append(&2, U32, List.replicate(U32, n, 258880), 258882 <> xs),
    1n+Nat.add(n, k)) == List.drop(&2, U32, xs, k) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      skip(m, xs, k)

def L.image_prefix_preserves_text(ns, tokens):
  match ns:
    case Nil{}:
      match tokens:
        case Nil{}:
          {==}
        case _ <> _:
          {==}
    case n <> rest:
      Equal.trans(List<&2, U32>, List.drop(&2, U32, I.insert(ns, tokens), L.width(ns)),
        List.drop(&2, U32, I.insert(rest, tokens), L.width(rest)), tokens,
        skip(U32.to_nat(n), I.insert(rest, tokens), L.width(rest)), L.image_prefix_preserves_text(rest, tokens))

def L.image_count_is_reported(asks, rows, places, tokens, render, forward, known, n):
  {==}
