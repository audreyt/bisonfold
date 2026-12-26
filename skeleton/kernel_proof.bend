import Base
import ./kernel.bend as K
import ./LAWS.bend as L
import ./kproof_nat.bend as N
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B
import 0x922883dfb92864314351fac0bbd64a8f/equal.bend as E

# Question isolation and causal attention.

def L.questions_are_alone(lens, row, far, band):
  match lens:
    case Nil{}:
      {==}
    case len <> rest:
      B.and_eq_true(Nat.is_eq(row, row), K.alone(K.questions(rest, Nat.add(row, len), far, band)),
        N.same(row), L.questions_are_alone(rest, Nat.add(row, len), far, band))

# The outer conjunction first tests the ranges, then the band.
def key_range(+row: Nat, +len: Nat, +far: Nat, +band: Nat, +r: Nat, +k: Nat,
    seen: {K.sees_row(K.See{row, len, row, far, band}, r, k) == True{} : Bool})
    -> {Bool.and(Nat.is_le(row, k), Nat.is_lt(k, Nat.add(row, len))) == True{} : Bool}:
  +keys = Bool.and(Nat.is_le(row, k), Nat.is_lt(k, Nat.add(row, len)))
  +query = K.within(r, row, len)
  B.eq_true_of_and_right(query, keys,
    B.eq_true_of_and_left(Bool.and(query, keys),
      Bool.or(Nat.is_eq(band, 0n), Bool.and(Nat.is_le(k, r), Nat.is_lt(Nat.sub(r, k), band))), seen))

def L.nothing_before_the_question(row, len, far, band, r, k, seen):
  B.eq_true_of_and_left(Nat.is_le(row, k), Nat.is_lt(k, Nat.add(row, len)),
    key_range(row, len, far, band, r, k, seen))

def L.nothing_after_the_question(row, len, far, band, r, k, seen):
  B.eq_true_of_and_right(Nat.is_le(row, k), Nat.is_lt(k, Nat.add(row, len)),
    key_range(row, len, far, band, r, k, seen))

def L.sliding_is_causal(row, rows, near, far, reach, r, k, seen):
  ranges = Bool.and(K.within(r, row, rows), Bool.and(Nat.is_le(near, k), Nat.is_lt(k, Nat.add(row, rows))))
  B.eq_true_of_and_left(Nat.is_le(k, r), Nat.is_lt(Nat.sub(r, k), 1n+reach),
    B.eq_true_of_and_right(ranges, Bool.and(Nat.is_le(k, r), Nat.is_lt(Nat.sub(r, k), 1n+reach)), seen))

def L.remembered_is_the_same(lens, row, far, band, prefix):
  match lens:
    case Nil{}:
      {==}
    case len <> rest:
      -head = {K.See{Nat.add(row, prefix), len, Nat.add(row, prefix), far, band} : K.Look}
      -tail = K.moved(K.questions(rest, Nat.add(row, len), far, band), prefix)
      %N.shift(row, len, prefix) : {head <> tail == head <> K.questions(rest, _, far, band) : List<&2, K.Look>}
      %L.remembered_is_the_same(rest, Nat.add(row, len), far, band, prefix) : {head <> tail == head <> _ : List<&2, K.Look>}
      {==}

# Every in-window prefix token survives truncation to min(prefix, reach).

def L.nothing_in_the_window_is_forgotten(prefix, reach, row, len, r, back, in_question, in_state, in_window):
  +window = in_window
  +distance = Nat.add(r, back)
  close = N.drop_offset(r, back, reach, N.inclusive(distance, reach, window))
  +far = Nat.min(prefix, reach)
  kept = N.both_bounds(back, prefix, reach, in_state, close)
  B.and_eq_true(Bool.and(Nat.is_lt(r, len), Nat.is_le(back, far)), Nat.is_lt(distance, 1n+reach),
    B.and_eq_true(Nat.is_lt(r, len), Nat.is_le(back, far), in_question, kept), window)

def L.each_question_sees_its_window(lens, row, prefix, reach, r, back, in_state, in_window):
  match lens:
    case Nil{}:
      {==}
    case len <> rest:
      +state = in_state
      +window = in_window
      +far = Nat.min(prefix, reach)
      +seen = K.sees_back(K.See{row, len, row, far, 1n+reach}, r, back)
      +next = Nat.add(row, len)
      head = N.at_row(len, r, seen,
        h => L.nothing_in_the_window_is_forgotten(prefix, reach, row, len, r, back, h, state, window))
      B.and_eq_true(Bool.or(Nat.is_le(len, r), seen), K.all_see_back(K.questions(rest, next, far, 1n+reach), r, back),
        head, L.each_question_sees_its_window(rest, next, prefix, reach, r, back, state, window))

def L.the_whole_pass_sees_its_window(prefix, lens, reach, r, back, in_state, in_window):
  L.each_question_sees_its_window(lens, 0n, prefix, reach, r, back, in_state, in_window)

# Both pass layouts prepend the same prefix work to a shifted question list.
def after_prefix(-state: List<&2, K.Look>, lens: List<&2, Nat>, prefix: Nat, far: Nat, band: Nat)
    -> {List.append(&2, K.Look, state, K.questions(lens, prefix, far, band)) ==
        List.append(&2, K.Look, state, K.moved(K.questions(lens, 0n, far, band), prefix)) : List<&2, K.Look>}:
  %L.remembered_is_the_same(lens, 0n, far, band, prefix) :
    {List.append(&2, K.Look, state, _) == List.append(&2, K.Look, state, K.moved(K.questions(lens, 0n, far, band), prefix)) : List<&2, K.Look>}
  {==}

def L.new_is_state_then_remembered_in_full_layers(prefix, lens, reach, piece):
  after_prefix(K.whole(prefix), lens, prefix, prefix, 0n)

def L.new_is_state_then_remembered_in_sliding_layers(prefix, lens, reach, piece):
  after_prefix(K.pieces(prefix, prefix, 0n, piece, reach), lens, prefix, Nat.min(prefix, reach), 1n+reach)

# Question and prefix bands.

def L.questions_have_the_band(lens, row, far, band):
  match lens:
    case Nil{}:
      {==}
    case len <> rest:
      +next = Nat.add(row, len)
      B.and_eq_true(Nat.is_eq(band, band), K.banded(K.questions(rest, next, far, band), band),
        N.same(band), L.questions_have_the_band(rest, next, far, band))

def L.pieces_have_the_window(fuel, left, row, spare, reach):
  match fuel left:
    case 0n _:
      {==}
    case 1n+more 0n:
      {==}
    case 1n+more 1n+rest:
      +next = Nat.add(row, 1n+Nat.min(spare, rest))
      +remaining = Nat.sub(rest, spare)
      B.and_eq_true(Nat.is_eq(1n+reach, 1n+reach), K.banded(K.pieces(more, remaining, next, spare, reach), 1n+reach),
        N.same(reach), L.pieces_have_the_window(more, remaining, next, spare, reach))

def L.pieces_reach_back_over_the_window(fuel, left, row, spare, reach):
  match fuel left:
    case 0n _:
      {==}
    case 1n+more 0n:
      {==}
    case 1n+more 1n+rest:
      +next = Nat.add(row, 1n+Nat.min(spare, rest))
      +remaining = Nat.sub(rest, spare)
      +near = Nat.sub(row, reach)
      B.and_eq_true(Nat.is_eq(near, near), K.reaching(K.pieces(more, remaining, next, spare, reach), reach),
        N.same(near), L.pieces_reach_back_over_the_window(more, remaining, next, spare, reach))

# No fuel assumption is needed for safety. At every step the end is
# next + remaining, hence neither this piece nor its tail can pass it.
def L.state_sees_no_question(fuel, left, row, spare, reach):
  match fuel left:
    case 0n _:
      {==}
    case 1n+more 0n:
      {==}
    case 1n+more 1n+rest:
      +next = Nat.add(row, 1n+Nat.min(spare, rest))
      +remaining = Nat.sub(rest, spare)
      -tail = K.pieces(more, remaining, next, spare, reach)
      %N.piece_end(row, rest, spare) : {K.only_prefix(K.pieces(fuel, left, row, spare, reach), _) == True{} : Bool}
      +within = Nat.is_le(next, Nat.add(next, remaining))
      B.and_eq_true(Bool.and(within, True{}), K.only_prefix(tail, Nat.add(next, remaining)),
        B.and_eq_true(within, True{}, N.start_le_end(next, remaining), {==}),
        L.state_sees_no_question(more, remaining, next, spare, reach))

# With enough fuel, a nonempty suffix always has another step.
def L.pieces_cover_the_state(fuel, left, row, spare, reach, enough):
  match fuel left:
    case 0n 0n:
      Equal.sym(Nat, Nat.add(row, 0n), row, N.add_zero(row))
    case 0n 1n+rest:
      Empty.absurd({row == Nat.add(row, 1n+rest) : Nat}, B.false_ne_true(enough))
    case 1n+more 0n:
      Equal.sym(Nat, Nat.add(row, 0n), row, N.add_zero(row))
    case 1n+more 1n+rest:
      +next = Nat.add(row, 1n+Nat.min(spare, rest))
      +remaining = Nat.sub(rest, spare)
      -tail = K.pieces(more, remaining, next, spare, reach)
      fits = N.trans(remaining, rest, more, N.sub_bound(rest, spare), enough)
      %N.piece_end(row, rest, spare) : {K.looks_to(K.pieces(fuel, left, row, spare, reach), row) == _ : Nat}
      %Equal.sym(Bool, Nat.is_eq(row, row), True{}, N.same(row)) :
        {Bool.pick(Nat, _, K.looks_to(tail, next), 0n) == Nat.add(next, remaining) : Nat}
      L.pieces_cover_the_state(more, remaining, next, spare, reach, fits)

# Read positions and layer counts.

def L.one_reading_for_each_question(lens, row):
  match lens:
    case Nil{}:
      {==}
    case len <> rest:
      E.cong_succ(K.count(K.reads(rest, Nat.add(row, len))), K.count(rest),
        L.one_reading_for_each_question(rest, Nat.add(row, len)))

def last_index(+p: Nat) -> {Nat.is_eq(1n+Nat.sub(1n+p, 1n), 1n+p) == True{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      N.same(q)

def last_at(+row: Nat, +len: Nat) -> {Nat.is_eq(1n+Nat.sub(Nat.add(row, 1n+len), 1n), Nat.add(row, 1n+len)) == True{} : Bool}:
  %N.add_next(row, len) : {Nat.is_eq(1n+Nat.sub(_, 1n), _) == True{} : Bool}
  last_index(Nat.add(row, len))

def L.readings_are_the_last_tokens(lens, row, far, band, not_empty):
  match lens:
    case Nil{}:
      {==}
    case Con{0n, rest}:
      Empty.absurd({K.reads_end(K.reads(lens, row), K.questions(lens, row, far, band)) == True{} : Bool},
        B.true_ne_false(not_empty))
    case Con{1n+len, rest}:
      +end = Nat.add(row, 1n+len)
      B.and_eq_true(Nat.is_eq(1n+Nat.sub(end, 1n), end),
        K.reads_end(K.reads(rest, end), K.questions(rest, end, far, band)),
        last_at(row, len), L.readings_are_the_last_tokens(rest, end, far, band, not_empty))

def count_step(last: Bool, -layer: K.Layer, -n: Nat, tail: {n == Bool.pick(Nat, last, 0n, 1n) : Nat})
    -> {Nat.add(K.is_answers(K.beat(last, layer)), n) == 1n : Nat}:
  match last:
    case True{}:
      E.cong_succ(n, 0n, tail)
    case False{}:
      tail

def L.short_layers(layers):
  match layers:
    case Nil{}:
      {==}
    case layer <> rest:
      count_step(K.is_end(rest), layer, K.answers_in(K.walk(rest)), L.short_layers(rest))

def L.only_the_last_layer_is_short(layer, layers):
  L.short_layers(layer <> layers)

# Memory. Pass the branch test and its equation together so the proof
# can use the exact condition under which a room is retained.

def fit_step(keep: Bool, -key: Nat, size: Nat, budget: Nat, -rest: List<&2, K.Room>,
    test: {Nat.is_le(size, budget) == keep : Bool}, tail: N.le(K.held(rest), Nat.sub(budget, size)))
    -> N.le(K.held(K.keep_if(keep, K.Own{key, size}, rest)), budget):
  match keep:
    case True{}:
      N.charge(size, budget, K.held(rest), test, tail)
    case False{}:
      N.zero_le(budget)

def L.memory_stays_within_budget(rooms, budget):
  match rooms:
    case Nil{}:
      N.zero_le(budget)
    case K.Own{key, size} <> rest:
      fit_step(Nat.is_le(size, budget), key, size, budget, K.fit(rest, Nat.sub(budget, size)),
        {==}, L.memory_stays_within_budget(rest, Nat.sub(budget, size)))

def remove_step(same: Bool, -key: Nat, -room: K.Room, -rest: List<&2, K.Room>,
    test: {K.is_room(key, room) == same : Bool}, tail: {K.recalls(key, rest) == False{} : Bool})
    -> {K.recalls(key, K.put_unless(same, room, rest)) == False{} : Bool}:
  match same:
    case True{}:
      tail
    case False{}:
      %Equal.sym(Bool, K.is_room(key, room), False{}, test) : {Bool.or(_, K.recalls(key, rest)) == False{} : Bool}
      tail

def L.forgetting_works(key, rooms):
  match rooms:
    case Nil{}:
      {==}
    case room <> rest:
      remove_step(K.is_room(key, room), key, room, K.without(key, rest), {==}, L.forgetting_works(key, rest))

# Admission depends only on the three rejection tests, not the pass.

def refuse_long(none: Bool, empty: Bool, -plan: K.Pass)
    -> {K.runs(K.judge(none, empty, True{}, plan)) == False{} : Bool}:
  match none empty:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def L.too_long_is_refused(reach, piece, most, known, prefix, lens, long):
  +empty = Bool.or(Nat.is_eq(prefix, 0n), K.some_empty(lens))
  -plan = K.pass(known, prefix, lens, reach, piece)
  %Equal.sym(Bool, Nat.is_lt(most, Nat.add(prefix, K.total(lens))), True{}, long) :
    {K.runs(K.judge(K.no_question(lens), empty, _, plan)) == False{} : Bool}
  refuse_long(K.no_question(lens), empty, plan)

def same_verdict(none: Bool, empty: Bool, long: Bool, -a: K.Pass, -b: K.Pass)
    -> {K.runs(K.judge(none, empty, long, a)) == K.runs(K.judge(none, empty, long, b)) : Bool}:
  match none empty long:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def L.memory_does_not_change_the_verdict(body, prefix, lens):
  match body:
    case K.Can{reach, piece, most}:
      same_verdict(K.no_question(lens), Bool.or(Nat.is_eq(prefix, 0n), K.some_empty(lens)),
        Nat.is_lt(most, Nat.add(prefix, K.total(lens))),
        K.again(prefix, lens, reach), K.fresh(prefix, lens, reach, piece))

# Answers.

def L.a_higher_bound_holds_too(ps, low, p, bound):
  match ps:
    case Nil{}:
      {==}
    case x <> rest:
      +both = bound
      head = B.eq_true_of_and_left(Nat.is_le(x, low), K.none_above(rest, low), both)
      tail = B.eq_true_of_and_right(Nat.is_le(x, low), K.none_above(rest, low), both)
      B.and_eq_true(Nat.is_le(x, Nat.max(p, low)), K.none_above(rest, Nat.max(p, low)),
        N.widen(x, low, p, head), L.a_higher_bound_holds_too(rest, low, p, tail))

def L.nothing_beats_the_largest(ps):
  match ps:
    case Nil{}:
      {==}
    case p <> rest:
      +low = K.largest(rest)
      B.and_eq_true(Nat.is_le(p, Nat.max(p, low)), K.none_above(rest, Nat.max(p, low)),
        N.max_bound(p, low), L.a_higher_bound_holds_too(rest, low, p, L.nothing_beats_the_largest(rest)))

# A hit reads the head (including ties). Otherwise the search target
# is exactly the maximum of the tail, so its chosen index still applies.
def choose_step(hit: Bool, +p: Nat, +rest: List<&2, Nat>,
    test: {Nat.is_eq(p, Nat.max(p, K.largest(rest))) == hit : Bool},
    tail: {K.at(rest, K.choose(rest)) == K.largest(rest) : Nat})
    -> {K.at(p <> rest, Bool.pick(Nat, hit, 0n, 1n+K.first_of(rest, Nat.max(p, K.largest(rest))))) == Nat.max(p, K.largest(rest)) : Nat}:
  match hit:
    case True{}:
      N.equal(p, Nat.max(p, K.largest(rest)), test)
    case False{}:
      %N.max_miss(p, K.largest(rest), test) : {K.at(rest, K.first_of(rest, _)) == _ : Nat}
      tail

def L.the_chosen_one_is_the_largest(ps):
  match ps:
    case Nil{}:
      {==}
    case p <> rest:
      choose_step(Nat.is_eq(p, Nat.max(p, K.largest(rest))), p, rest, {==}, L.the_chosen_one_is_the_largest(rest))

def L.confidence_in_a_choice_is_a_share(one, ps):
  excess = Nat.sub(Nat.mul(K.count(ps), K.largest(ps)), K.total(ps))
  scale = Nat.mul(Nat.sub(K.count(ps), 1n), K.total(ps))
  N.min_bound(one, Nat.div(Nat.mul(one, excess), scale))

def L.confidence_in_a_level_is_a_share(one, ps):
  distance = Nat.mul(K.spread(ps, 0n, K.choose(ps)), Nat.mul(2n, K.count(ps)))
  scale = Nat.mul(K.total(ps), K.even_spread(ps, 0n, Nat.sub(K.count(ps), 1n)))
  N.sub_bound(one, K.share(one, distance, scale))
