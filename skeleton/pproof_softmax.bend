import Base
import ./softmax.bend as X
import ./session.bend as S
import ./kernel.bend as K
import ./pproof_softmax_laws.bend as L
import 0x922883dfb92864314351fac0bbd64a8f/equal.bend as E
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B

def L.logit_bits_round_trip(row):
  match row:
    case Nil{}:
      {==}
    case U32{bits} <> rest:
      %L.logit_bits_round_trip(rest) : {U32{bits} <> L.recover(X.numbers(rest)) == U32{bits} <> _ : List<&2, U32>}
      {==}

# Generalize the two reductions before descending the row. They must be
# the same for each position, not recomputed on successively shorter tails.
def parts(row: List<&2, U32>, peak: F32, total: F32) -> List<&2, Nat>:
  X.parts(X.weigh(X.numbers(row), peak), total)

def parts_length(+row: List<&2, U32>, +peak: F32, +total: F32) ->
  {List.length(&2, Nat, parts(row, peak, total)) == List.length(&2, U32, row) : Nat}:
  match row:
    case Nil{}:
      {==}
    case _ <> more:
      E.cong_succ(List.length(&2, Nat, parts(more, peak, total)), List.length(&2, U32, more), parts_length(more, peak, total))

def L.one_share_per_logit(row):
  parts_length(row, L.peak(row), L.denominator(row))

def part_at(+row: List<&2, U32>, +i: Nat, +peak: F32, +total: F32) ->
  {List.get(&2, Nat, parts(row, peak, total), i) == L.component(List.get(&2, U32, row, i), peak, total) : Maybe<&2, Nat>}:
  match row i:
    case Nil{} _:
      {==}
    case _ <> _ 0n:
      {==}
    case _ <> rest 1n+j:
      part_at(rest, j, peak, total)

def L.normalized_in_place(row, i):
  part_at(row, i, L.peak(row), L.denominator(row))

def L.equal_logits_have_equal_shares(row, i, j, same):
  %Equal.sym(Maybe<&2, Nat>, L.share_at(row, j), L.component(List.get(&2, U32, row, j), L.peak(row), L.denominator(row)), L.normalized_in_place(row, j)) : {L.share_at(row, i) == _ : Maybe<&2, Nat>}
  %same : {L.share_at(row, i) == L.component(_, L.peak(row), L.denominator(row)) : Maybe<&2, Nat>}
  L.normalized_in_place(row, i)

def L.ragged_shape_is_preserved(rows):
  match rows:
    case Nil{}:
      {==}
    case row <> rest:
      %L.ragged_shape_is_preserved(rest) : {L.widths(X.shares(row <> rest)) == List.length(&2, U32, row) <> _ : List<&2, Nat>}
      %L.one_share_per_logit(row) : {L.widths(X.shares(row <> rest)) == _ <> L.widths(X.shares(rest)) : List<&2, Nat>}
      {==}

def L.splitting_a_batch_changes_nothing(left, right):
  match left:
    case Nil{}:
      {==}
    case row <> rest:
      %L.splitting_a_batch_changes_nothing(rest, right) : {X.shares(List.append(&2, List<&2, U32>, row <> rest, right)) == X.of_logits(X.numbers(row)) <> _ : List<&2, List<&2, Nat>>}
      {==}

def L.same_row_as_alone(before, row, after):
  match before:
    case Nil{}:
      {==}
    case _ <> rest:
      L.same_row_as_alone(rest, row, after)

def L.one_row_per_question(counts, logits, wide):
  match counts:
    case Nil{}:
      {==}
    case _ <> rest:
      +next = List.drop(&2, U32, logits, wide)
      %L.one_row_per_question(rest, next, wide) : {1n+List.length(&2, List<&2, Nat>, X.shares(S.logit_rows(rest, next, wide))) == 1n+_ : Nat}
      {==}

# A row occupies `wide` machine slots. Taking the used prefix and skipping
# the entire stride leave exactly the desired width and enough for the rest.
def enough_for_tail(+xs: List<&2, U32>, +wide: Nat, +remaining: Nat,
  enough: {Nat.is_le(Nat.add(wide, remaining), List.length(&2, U32, xs)) == True{} : Bool}) ->
  {Nat.is_le(remaining, List.length(&2, U32, List.drop(&2, U32, xs, wide))) == True{} : Bool}:
  match xs wide:
    case Nil{} 0n:
      enough
    case Nil{} 1n+_:
      Empty.absurd({Nat.is_le(remaining, 0n) == True{} : Bool}, B.false_ne_true()(enough))
    case _ <> _ 0n:
      enough
    case _ <> rest 1n+w:
      enough_for_tail(rest, w, remaining, enough)

def prefix_length(+n: Nat, +wide: Nat, +xs: List<&2, U32>, +remaining: Nat,
  fit: {Nat.is_le(n, wide) == True{} : Bool},
  enough: {Nat.is_le(Nat.add(wide, remaining), List.length(&2, U32, xs)) == True{} : Bool}) ->
  {List.length(&2, U32, List.take(&2, U32, xs, n)) == n : Nat}:
  match n wide xs:
    case 0n _ Nil{}:
      {==}
    case 0n _ _ <> _:
      {==}
    case 1n+p 0n _:
      Empty.absurd({List.length(&2, U32, List.take(&2, U32, xs, 1n+p)) == 1n+p : Nat}, B.false_ne_true()(fit))
    case 1n+p 1n+w Nil{}:
      Empty.absurd({0n == 1n+p : Nat}, B.false_ne_true()(enough))
    case 1n+p 1n+w _ <> rest:
      E.cong_succ(List.length(&2, U32, List.take(&2, U32, rest, p)), p, prefix_length(p, w, rest, remaining, fit, enough))

def raw_widths(+counts: List<&2, Nat>, +logits: List<&2, U32>, +wide: Nat,
  +fit: {K.none_above(counts, wide) == True{} : Bool},
  +enough: {Nat.is_le(Nat.mul(List.length(&2, Nat, counts), wide), List.length(&2, U32, logits)) == True{} : Bool}) ->
  {S.lengths(S.logit_rows(counts, logits, wide)) == counts : List<&2, Nat>}:
  match counts:
    case Nil{}:
      {==}
    case n <> rest:
      +next = List.drop(&2, U32, logits, wide)
      +remaining = Nat.mul(List.length(&2, Nat, rest), wide)
      first = B.eq_true_of_and_left(Nat.is_le(n, wide), K.none_above(rest, wide), fit)
      later = B.eq_true_of_and_right(Nat.is_le(n, wide), K.none_above(rest, wide), fit)
      %prefix_length(n, wide, logits, remaining, first, enough) : {S.lengths(S.logit_rows(n <> rest, logits, wide)) == _ <> rest : List<&2, Nat>}
      %raw_widths(rest, next, wide, later, enough_for_tail(logits, wide, remaining, enough)) : {S.lengths(S.logit_rows(n <> rest, logits, wide)) == List.length(&2, U32, List.take(&2, U32, logits, n)) <> _ : List<&2, Nat>}
      {==}

def L.padding_is_not_an_answer(counts, logits, wide, fit, enough):
  %raw_widths(counts, logits, wide, fit, enough) : {L.widths(X.shares(S.logit_rows(counts, logits, wide))) == _ : List<&2, Nat>}
  L.ragged_shape_is_preserved(S.logit_rows(counts, logits, wide))
