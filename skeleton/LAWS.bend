# What the bison-1 runtime promises, for every request.
#
# Read this file first. It is about kernel.bend, which decides everything.
#
# NOT promised here: that the model answers well, that the tokenizer or the
# arithmetic on the GPU is right, or that the host does
# what it is told. Tests against the reference engine cover those.

import Base
import ./kernel.bend as K

# --- Questions do not influence each other ----------------------------------

# A question sees the state and itself, and no other question.
law questions_are_alone:
  for +lens: List<&2, Nat>
  for +row: Nat
  for +far: Nat
  for +band: Nat
  {K.alone(K.questions(lens, row, far, band)) == True{} : Bool}

# In the words of tokens: what row r sees in this pass is not before its question.
law nothing_before_the_question:
  for +row: Nat
  for +len: Nat
  for +far: Nat
  for +band: Nat
  for +r: Nat
  for +k: Nat
  for seen: {K.sees_row(K.See{row, len, row, far, band}, r, k) == True{} : Bool}
  {Nat.is_le(row, k) == True{} : Bool}

law nothing_after_the_question:
  for +row: Nat
  for +len: Nat
  for +far: Nat
  for +band: Nat
  for +r: Nat
  for +k: Nat
  for seen: {K.sees_row(K.See{row, len, row, far, band}, r, k) == True{} : Bool}
  {Nat.is_lt(k, Nat.add(row, len)) == True{} : Bool}

# --- A remembered state gives the same answer as a new one --------------------

# With the state remembered, each question sees what it saw the first time.
law remembered_is_the_same:
  for +lens: List<&2, Nat>
  for +row: Nat
  for +far: Nat
  for +band: Nat
  for +prefix: Nat
  {K.moved(K.questions(lens, row, far, band), prefix) == K.questions(lens, Nat.add(row, prefix), far, band) : List<&2, K.Look>}

# The state never sees a question. So it may be remembered.
law state_sees_no_question:
  for +fuel: Nat
  for +left: Nat
  for +row: Nat
  for +spare: Nat
  for +reach: Nat
  {K.only_prefix(K.pieces(fuel, left, row, spare, reach), Nat.add(row, left)) == True{} : Bool}

# Sliding layers remember only the end of the state, and that is enough.
law nothing_in_the_window_is_forgotten:
  for +prefix: Nat
  for +reach: Nat
  for +row: Nat
  for +len: Nat
  for +r: Nat
  for +back: Nat
  for in_question: {Nat.is_lt(r, len) == True{} : Bool}
  for in_state: {Nat.is_le(back, prefix) == True{} : Bool}
  for in_window: {Nat.is_lt(Nat.add(r, back), 1n+reach) == True{} : Bool}
  {K.sees_back(K.See{row, len, row, Nat.min(prefix, reach), 1n+reach}, r, back) == True{} : Bool}

# A step on the way to the next law.
law each_question_sees_its_window:
  for +lens: List<&2, Nat>
  for +row: Nat
  for +prefix: Nat
  for +reach: Nat
  for +r: Nat
  for +back: Nat
  for in_state: {Nat.is_le(back, prefix) == True{} : Bool}
  for in_window: {Nat.is_lt(Nat.add(r, back), 1n+reach) == True{} : Bool}
  {K.all_see_back(K.questions(lens, row, Nat.min(prefix, reach), 1n+reach), r, back) == True{} : Bool}

# The same for the whole pass that is run when the state is remembered.
law the_whole_pass_sees_its_window:
  for +prefix: Nat
  for +lens: List<&2, Nat>
  for +reach: Nat
  for +r: Nat
  for +back: Nat
  for in_state: {Nat.is_le(back, prefix) == True{} : Bool}
  for in_window: {Nat.is_lt(Nat.add(r, back), 1n+reach) == True{} : Bool}
  {K.all_see_back(K.sliding_of(K.again(prefix, lens, reach)), r, back) == True{} : Bool}

# A new state runs the state, and then exactly what a remembered one runs.
law new_is_state_then_remembered_in_full_layers:
  for +prefix: Nat
  for +lens: List<&2, Nat>
  for +reach: Nat
  for +piece: Nat
  {K.full_of(K.fresh(prefix, lens, reach, piece)) == List.append(&2, K.Look, K.whole(prefix), K.moved(K.full_of(K.again(prefix, lens, reach)), prefix)) : List<&2, K.Look>}

law new_is_state_then_remembered_in_sliding_layers:
  for +prefix: Nat
  for +lens: List<&2, Nat>
  for +reach: Nat
  for +piece: Nat
  {K.sliding_of(K.fresh(prefix, lens, reach, piece)) == List.append(&2, K.Look, K.pieces(prefix, prefix, 0n, piece, reach), K.moved(K.sliding_of(K.again(prefix, lens, reach)), prefix)) : List<&2, K.Look>}

# --- Sliding layers are causal, with the window of the model ------------------

law sliding_is_causal:
  for +row: Nat
  for +rows: Nat
  for +near: Nat
  for +far: Nat
  for +reach: Nat
  for +r: Nat
  for +k: Nat
  for seen: {K.sees_row(K.See{row, rows, near, far, 1n+reach}, r, k) == True{} : Bool}
  {Nat.is_le(k, r) == True{} : Bool}

law pieces_have_the_window:
  for +fuel: Nat
  for +left: Nat
  for +row: Nat
  for +spare: Nat
  for +reach: Nat
  {K.banded(K.pieces(fuel, left, row, spare, reach), 1n+reach) == True{} : Bool}

law pieces_reach_back_over_the_window:
  for +fuel: Nat
  for +left: Nat
  for +row: Nat
  for +spare: Nat
  for +reach: Nat
  {K.reaching(K.pieces(fuel, left, row, spare, reach), reach) == True{} : Bool}

law questions_have_the_band:
  for +lens: List<&2, Nat>
  for +row: Nat
  for +far: Nat
  for +band: Nat
  {K.banded(K.questions(lens, row, far, band), band) == True{} : Bool}

# --- No row is lost, and none is computed twice -------------------------------

law pieces_cover_the_state:
  for +fuel: Nat
  for +left: Nat
  for +row: Nat
  for +spare: Nat
  for +reach: Nat
  for enough: {Nat.is_le(left, fuel) == True{} : Bool}
  {K.looks_to(K.pieces(fuel, left, row, spare, reach), row) == Nat.add(row, left) : Nat}

law one_reading_for_each_question:
  for +lens: List<&2, Nat>
  for +row: Nat
  {K.count(K.reads(lens, row)) == K.count(lens) : Nat}

law readings_are_the_last_tokens:
  for +lens: List<&2, Nat>
  for +row: Nat
  for +far: Nat
  for +band: Nat
  for not_empty: {K.some_empty(lens) == False{} : Bool}
  {K.reads_end(K.reads(lens, row), K.questions(lens, row, far, band)) == True{} : Bool}

# A step on the way to the next law.
law short_layers:
  for +layers: List<&2, K.Layer>
  {K.answers_in(K.walk(layers)) == Bool.pick(Nat, K.is_end(layers), 0n, 1n) : Nat}

# Only the last layer leaves rows out.
law only_the_last_layer_is_short:
  for +layer: K.Layer
  for +layers: List<&2, K.Layer>
  {K.answers_in(K.walk(layer <> layers)) == 1n : Nat}

# --- Memory -------------------------------------------------------------------

law memory_stays_within_budget:
  for +rooms: List<&2, K.Room>
  for +budget: Nat
  {Nat.is_le(K.held(K.fit(rooms, budget)), budget) == True{} : Bool}

law forgetting_works:
  for +key: Nat
  for +rooms: List<&2, K.Room>
  {K.recalls(key, K.without(key, rooms)) == False{} : Bool}

# --- Requests -----------------------------------------------------------------

# Too long is refused, never cut.
law too_long_is_refused:
  for +reach: Nat
  for +piece: Nat
  for +most: Nat
  for +known: Bool
  for +prefix: Nat
  for +lens: List<&2, Nat>
  for long: {Nat.is_lt(most, Nat.add(prefix, K.total(lens))) == True{} : Bool}
  {K.runs(K.decide(K.Can{reach, piece, most}, known, prefix, lens)) == False{} : Bool}

# Whether we remember the state does not change whether we answer.
law memory_does_not_change_the_verdict:
  for +body: K.Body
  for +prefix: Nat
  for +lens: List<&2, Nat>
  {K.runs(K.decide(body, True{}, prefix, lens)) == K.runs(K.decide(body, False{}, prefix, lens)) : Bool}

# --- Answers ------------------------------------------------------------------

# A step on the way to the next law.
law a_higher_bound_holds_too:
  for +ps: List<&2, Nat>
  for +low: Nat
  for +p: Nat
  for bound: {K.none_above(ps, low) == True{} : Bool}
  {K.none_above(ps, Nat.max(p, low)) == True{} : Bool}

law nothing_beats_the_largest:
  for +ps: List<&2, Nat>
  {K.none_above(ps, K.largest(ps)) == True{} : Bool}

law the_chosen_one_is_the_largest:
  for +ps: List<&2, Nat>
  {K.at(ps, K.choose(ps)) == K.largest(ps) : Nat}

law confidence_in_a_choice_is_a_share:
  for +one: Nat
  for +ps: List<&2, Nat>
  {Nat.is_le(K.sure(one, ps), one) == True{} : Bool}

law confidence_in_a_level_is_a_share:
  for +one: Nat
  for +ps: List<&2, Nat>
  {Nat.is_le(K.settled(one, ps), one) == True{} : Bool}
