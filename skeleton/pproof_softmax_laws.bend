# Structural guarantees about the actual F32 program. Arithmetic operations
# are opaque: no assumption about accuracy, finiteness or an exact sum of 1.
import Base
import ./softmax.bend as X
import ./session.bend as S
import ./kernel.bend as K

def recover(xs: List<&2, F32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case F32{bits} <> rest:
      U32{bits} <> recover(rest)

law logit_bits_round_trip:
  for +row: List<&2, U32>
  {recover(X.numbers(row)) == row : List<&2, U32>}

law one_share_per_logit:
  for +row: List<&2, U32>
  {List.length(&2, Nat, X.of_logits(X.numbers(row))) == List.length(&2, U32, row) : Nat}

# Observe any input position independently, using one common maximum and
# denominator for the entire row. Missing positions must stay missing.
def component(at: Maybe<&2, U32>, peak: F32, total: F32) -> Maybe<&2, Nat>:
  match at:
    case None{}:
      None{}
    case Some{word}:
      w = F32.exp((X.number(word) - peak : F32))
      Some{F32.to_nat((w / total * 1000000.0 + 0.5 : F32))}

def peak(+row: List<&2, U32>) -> F32:
  X.top(X.numbers(row), F32.neg(1000000.0))

def denominator(+row: List<&2, U32>) -> F32:
  X.sum(X.weigh(X.numbers(row), peak(row)), 0.0)

def share_at(row: List<&2, U32>, i: Nat) -> Maybe<&2, Nat>:
  List.get(&2, Nat, X.of_logits(X.numbers(row)), i)

law normalized_in_place:
  for +row: List<&2, U32>
  for +i: Nat
  {share_at(row, i) == component(List.get(&2, U32, row, i), peak(row), denominator(row)) : Maybe<&2, Nat>}

law equal_logits_have_equal_shares:
  for +row: List<&2, U32>
  for +i: Nat
  for +j: Nat
  for same: {List.get(&2, U32, row, i) == List.get(&2, U32, row, j) : Maybe<&2, U32>}
  {share_at(row, i) == share_at(row, j) : Maybe<&2, Nat>}

def widths(rows: List<&2, List<&2, Nat>>) -> List<&2, Nat>:
  match rows:
    case Nil{}:
      Nil{}
    case row <> rest:
      List.length(&2, Nat, row) <> widths(rest)

law ragged_shape_is_preserved:
  for +rows: List<&2, List<&2, U32>>
  {widths(X.shares(rows)) == S.lengths(rows) : List<&2, Nat>}

law splitting_a_batch_changes_nothing:
  for +left: List<&2, List<&2, U32>>
  for +right: List<&2, List<&2, U32>>
  {X.shares(List.append(&2, List<&2, U32>, left, right)) == List.append(&2, List<&2, Nat>, X.shares(left), X.shares(right)) : List<&2, List<&2, Nat>>}

law same_row_as_alone:
  for +before: List<&2, List<&2, U32>>
  for +row: List<&2, U32>
  for +after: List<&2, List<&2, U32>>
  {List.get(&2, List<&2, Nat>, X.shares(List.append(&2, List<&2, U32>, before, row <> after)), List.length(&2, List<&2, U32>, before)) == Some{X.of_logits(X.numbers(row))} : Maybe<&2, List<&2, Nat>>}

# Interface with the machine: one output row per question even if logits
# are missing. Exact slot counts need a full rectangular buffer.
law one_row_per_question:
  for +counts: List<&2, Nat>
  for +logits: List<&2, U32>
  for +wide: Nat
  {List.length(&2, List<&2, Nat>, X.shares(S.logit_rows(counts, logits, wide))) == List.length(&2, Nat, counts) : Nat}

law padding_is_not_an_answer:
  for +counts: List<&2, Nat>
  for +logits: List<&2, U32>
  for +wide: Nat
  for fit: {K.none_above(counts, wide) == True{} : Bool}
  for enough: {Nat.is_le(Nat.mul(List.length(&2, Nat, counts), wide), List.length(&2, U32, logits)) == True{} : Bool}
  {widths(X.shares(S.logit_rows(counts, logits, wide))) == counts : List<&2, Nat>}
