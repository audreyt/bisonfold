import Base
import ./kernel.bend as K
import ./session.bend as S
import ./session_laws.bend as L
import ./sproof_base.bend as P

# bend-mathlib@0.8.2.0
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B
import 0x922883dfb92864314351fac0bbd64a8f/equal.bend as E

# Each counted part leaves the rest of the row untouched.
def L.turns_are_read_back(xs, rest):
  match xs:
    case Nil{}:
      {==}
    case K.Put{a, b, c} <> more:
      Equal.cong(L.Turns, L.Turns, t => L.one_turn(K.Put{a, b, c}, t),
        L.turns_after(S.turns_part(more, rest)), L.TurnsAnd{more, rest},
        L.turns_are_read_back(more, rest))

def L.looks_are_read_back(xs, rest):
  match xs:
    case Nil{}:
      {==}
    case K.See{a, b, c, d, e} <> more:
      Equal.cong(L.Looks, L.Looks, t => L.one_look(K.See{a, b, c, d, e}, t),
        L.looks_after(S.looks_part(more, rest)), L.LooksAnd{more, rest},
        L.looks_are_read_back(more, rest))

def L.numbers_are_read_back(xs, rest):
  match xs:
    case Nil{}:
      {==}
    case x <> more:
      Equal.cong(L.Plain, L.Plain, t => L.one_plain(x, t),
        L.plain_after(S.plain_part(more, rest)), L.PlainAnd{more, rest},
        L.numbers_are_read_back(more, rest))

def read_plain_part(+xs: List<&2, Nat>, +rest: List<&2, Nat>) -> {L.PlainAnd{xs, rest} == L.plain_after(S.plain_part(xs, rest)) : L.Plain}:
  Equal.sym(L.Plain, L.plain_after(S.plain_part(xs, rest)), L.PlainAnd{xs, rest}, L.numbers_are_read_back(xs, rest))

def read_turns_part(+xs: List<&2, K.Turn>, +rest: List<&2, Nat>) -> {L.TurnsAnd{xs, rest} == L.turns_after(S.turns_part(xs, rest)) : L.Turns}:
  Equal.sym(L.Turns, L.turns_after(S.turns_part(xs, rest)), L.TurnsAnd{xs, rest}, L.turns_are_read_back(xs, rest))

def read_looks_part(+xs: List<&2, K.Look>, +rest: List<&2, Nat>) -> {L.LooksAnd{xs, rest} == L.looks_after(S.looks_part(xs, rest)) : L.Looks}:
  Equal.sym(L.Looks, L.looks_after(S.looks_part(xs, rest)), L.LooksAnd{xs, rest}, L.looks_are_read_back(xs, rest))

def L.the_whole_score_is_read_back(pass, beats, wide):
  match pass:
    case K.Do{turns, full, sliding, reads, kept}:
      +r = S.plain_part(reads, Nil{})
      +s = S.looks_part(sliding, r)
      +f = S.looks_part(full, s)
      +t = S.turns_part(turns, f)
      +out = {L.Scored{K.Do{turns, full, sliding, reads, kept}, beats, wide} : L.Score}
      %read_plain_part(beats, t) : {L.with_beats(_, kept, wide) == out : L.Score}
      %read_turns_part(turns, f) : {L.with_turns(_, kept, beats, wide) == out : L.Score}
      %read_looks_part(full, s) : {L.with_full(_, turns, kept, beats, wide) == out : L.Score}
      %read_looks_part(sliding, r) : {L.with_sliding(_, turns, full, kept, beats, wide) == out : L.Score}
      %read_plain_part(reads, Nil{}) : {L.with_reads(_, turns, full, sliding, kept, beats, wide) == out : L.Score}
      {==}

def L.beats_are_read_back(beat):
  match beat:
    case K.Every{K.Full{}}:
      {==}
    case K.Every{K.Sliding{}}:
      {==}
    case K.Answers{K.Full{}}:
      {==}
    case K.Answers{K.Sliding{}}:
      {==}

# Counting and reassembling token rows.
def L.length_of_joined(a, b):
  match a:
    case Nil{}:
      {==}
    case x <> xs:
      E.cong_succ(List.length(&2, U32, List.append(&2, U32, xs, b)),
        Nat.add(List.length(&2, U32, xs), List.length(&2, U32, b)), L.length_of_joined(xs, b))

def L.flat_length(questions):
  match questions:
    case Nil{}:
      {==}
    case x <> xs:
      %L.flat_length(xs) : {List.length(&2, U32, S.flat(x <> xs)) == Nat.add(List.length(&2, U32, x), _) : Nat}
      L.length_of_joined(x, S.flat(xs))

def L.a_row_for_each_token(known, state, questions):
  match known:
    case True{}:
      L.flat_length(questions)
    case False{}:
      %L.flat_length(questions) : {List.length(&2, U32, S.rows_of(False{}, state, questions)) == Nat.add(List.length(&2, U32, state), _) : Nat}
      L.length_of_joined(state, S.flat(questions))

def L.take_and_drop(xs, n):
  match xs n:
    case Nil{} _:
      {==}
    case x <> rest 0n:
      {==}
    case x <> rest 1n+p:
      %L.take_and_drop(rest, p) : {List.append(&2, U32, List.take(&2, U32, x <> rest, 1n+p), List.drop(&2, U32, x <> rest, 1n+p)) == x <> _ : List<&2, U32>}
      {==}

def L.joining_is_associative(a, b, c):
  match a:
    case Nil{}:
      {==}
    case x <> xs:
      %L.joining_is_associative(xs, b, c) : {List.append(&2, U32, List.append(&2, U32, x <> xs, b), c) == x <> _ : List<&2, U32>}
      {==}

# A nonempty common prefix forces a matching head and bounds the tail.
def common_step(same: Bool, -n: Nat, -m: Nat, h: {Nat.is_le(1n+n, S.common_if(same, m)) == True{} : Bool}) -> {Bool.and(same, Nat.is_le(n, m)) == True{} : Bool}:
  match same:
    case True{}:
      h
    case False{}:
      h

def L.up_to_common_they_are_alike(a, b, n, few):
  match a b n:
    case Nil{} Nil{} _:
      {==}
    case Nil{} y <> ys 0n:
      {==}
    case Nil{} y <> ys 1n+p:
      P.impossible({y <> List.take(&2, U32, ys, p) == Nil{} : List<&2, U32>}, few)
    case x <> xs Nil{} 0n:
      {==}
    case x <> xs Nil{} 1n+p:
      P.impossible({Nil{} == x <> List.take(&2, U32, xs, p) : List<&2, U32>}, few)
    case x <> xs y <> ys 0n:
      {==}
    case x <> xs y <> ys 1n+p:
      +same = U32.is_eq(x, y)
      +bound = Nat.is_le(p, S.common(xs, ys))
      +step = common_step(same, p, S.common(xs, ys), few)
      heads = P.token_eq(x, y, B.eq_true_of_and_left(same, bound, step))
      tails = L.up_to_common_they_are_alike(xs, ys, p, B.eq_true_of_and_right(same, bound, step))
      E.cong2(U32, List<&2, U32>, List<&2, U32>, z => zs => z <> zs,
        y, x, List.take(&2, U32, ys, p), List.take(&2, U32, xs, p), Equal.sym(U32, x, y, heads), tails)

def one_text(+x: List<&2, U32>, +first: List<&2, U32>, +tail: List<&2, U32>, +n: Nat,
    few: {Nat.is_le(n, S.common(first, x)) == True{} : Bool}) ->
    {List.append(&2, U32, List.take(&2, U32, first, n), List.append(&2, U32, List.drop(&2, U32, x, n), tail)) == List.append(&2, U32, x, tail) : List<&2, U32>}:
  +start = List.take(&2, U32, x, n)
  +rest = List.drop(&2, U32, x, n)
  %L.up_to_common_they_are_alike(first, x, n, few) : {List.append(&2, U32, _, List.append(&2, U32, rest, tail)) == List.append(&2, U32, x, tail) : List<&2, U32>}
  %L.joining_is_associative(start, rest, tail) : {_ == List.append(&2, U32, x, tail) : List<&2, U32>}
  %L.take_and_drop(x, n) : {List.append(&2, U32, List.append(&2, U32, start, rest), tail) == List.append(&2, U32, _, tail) : List<&2, U32>}
  {==}

def L.state_and_question_are_the_text_up_to(all, first, tail, n, few):
  match all:
    case Nil{}:
      {==}
    case x <> xs:
      +both = P.le_min(n, S.common(first, x), S.shared(xs, first), few)
      +a = Nat.is_le(n, S.common(first, x))
      +b = Nat.is_le(n, S.shared(xs, first))
      +start = List.take(&2, U32, first, n)
      +row = List.append(&2, U32, List.drop(&2, U32, x, n), tail)
      +rest = L.all_after(start, S.after_shared(xs, n, tail))
      %one_text(x, first, tail, n, B.eq_true_of_and_left(a, b, both)) : {List.append(&2, U32, start, row) <> rest == _ <> L.all_before(xs, tail) : List<&2, List<&2, U32>>}
      %L.state_and_question_are_the_text_up_to(xs, first, tail, n, B.eq_true_of_and_right(a, b, both)) : {List.append(&2, U32, start, row) <> rest == List.append(&2, U32, start, row) <> _ : List<&2, List<&2, U32>>}
      {==}

def L.state_and_question_are_the_text(all, first, tail):
  +n = S.shared(all, first)
  L.state_and_question_are_the_text_up_to(all, first, tail, n, P.le_refl(n))

# Each logit row uses the requested prefix and advances by the full width.
def L.no_question_is_wider(counts, low, count, bound):
  match counts:
    case Nil{}:
      {==}
    case n <> ns:
      +h = bound
      +a = Nat.is_le(n, low)
      +b = L.none_wider(ns, low)
      B.and_eq_true(Nat.is_le(n, Nat.max(count, low)), L.none_wider(ns, Nat.max(count, low)),
        P.le_max_right(n, count, low, B.eq_true_of_and_left(a, b, h)),
        L.no_question_is_wider(ns, low, count, B.eq_true_of_and_right(a, b, h)))

def L.the_widest_is_wide_enough(counts):
  match counts:
    case Nil{}:
      {==}
    case n <> ns:
      +low = S.widest(ns)
      B.and_eq_true(Nat.is_le(n, Nat.max(n, low)), L.none_wider(ns, Nat.max(n, low)),
        P.le_max_left(n, low), L.no_question_is_wider(ns, low, n, L.the_widest_is_wide_enough(ns)))

def L.take_from_the_first(a, b, n, enough):
  match a b n:
    case Nil{} Nil{} _:
      {==}
    case Nil{} x <> xs 0n:
      {==}
    case Nil{} x <> xs 1n+p:
      P.impossible({x <> List.take(&2, U32, xs, p) == Nil{} : List<&2, U32>}, enough)
    case x <> xs _ 0n:
      {==}
    case x <> xs _ 1n+p:
      %L.take_from_the_first(xs, b, p, enough) : {x <> List.take(&2, U32, List.append(&2, U32, xs, b), p) == x <> _ : List<&2, U32>}
      {==}

def L.drop_the_first(a, b):
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} x <> xs:
      {==}
    case x <> xs _:
      L.drop_the_first(xs, b)

def L.each_question_has_its_own_logits(counts, rows, wide, as_many, long, fits):
  match counts rows:
    case Nil{} _:
      {==}
    case n <> ns Nil{}:
      P.impossible({S.logit_rows(n <> ns, Nil{}, wide) == Nil{} : List<&2, List<&2, U32>>}, as_many)
    case n <> ns row <> more:
      +all_long = long
      +all_fit = fits
      +size = List.length(&2, U32, row)
      +a = Nat.is_eq(size, wide)
      +b = L.all_long(more, wide)
      +c = Nat.is_le(n, wide)
      +d = L.none_wider(ns, wide)
      +width = P.nat_eq(size, wide, B.eq_true_of_and_left(a, b, all_long))
      enough = E.subst(Nat, v => {Nat.is_le(n, v) == True{} : Bool}, wide, size,
        Equal.sym(Nat, size, wide, width), B.eq_true_of_and_left(c, d, all_fit))
      +xs = S.flat(more)
      +logits = List.append(&2, U32, row, xs)
      +first = List.take(&2, U32, logits, n)
      +rest = S.logit_rows(ns, List.drop(&2, U32, logits, wide), wide)
      %L.take_from_the_first(row, xs, n, enough) : {first <> rest == _ <> L.each_taken(ns, more) : List<&2, List<&2, U32>>}
      %L.each_question_has_its_own_logits(ns, more, wide, as_many, B.eq_true_of_and_right(a, b, all_long), B.eq_true_of_and_right(c, d, all_fit)) : {first <> rest == first <> _ : List<&2, List<&2, U32>>}
      %L.drop_the_first(row, xs) : {first <> rest == first <> S.logit_rows(ns, _, wide) : List<&2, List<&2, U32>>}
      %width : {first <> S.logit_rows(ns, List.drop(&2, U32, logits, _), wide) == first <> S.logit_rows(ns, List.drop(&2, U32, logits, size), wide) : List<&2, List<&2, U32>>}
      {==}

# The running comparison can only succeed if its incoming flag was true.
def same_flag(a: List<&2, U32>, b: List<&2, U32>, flag: Bool, yes: {S.same(a, b, flag) == True{} : Bool}) -> {flag == True{} : Bool}:
  match a b flag:
    case _ _ True{}:
      {==}
    case Nil{} Nil{} False{}:
      yes
    case Nil{} _ <> _ False{}:
      yes
    case _ <> _ Nil{} False{}:
      yes
    case _ <> _ _ <> _ False{}:
      yes

def L.same_means_equal(a, b, yes):
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} y <> ys:
      P.impossible({Nil{} == y <> ys : List<&2, U32>}, yes)
    case x <> xs Nil{}:
      P.impossible({x <> xs == Nil{} : List<&2, U32>}, yes)
    case x <> xs y <> ys:
      +h = yes
      +same = same_flag(xs, ys, U32.is_eq(x, y), h)
      tails = E.subst(Bool, f => {S.same(xs, ys, f) == True{} : Bool}, U32.is_eq(x, y), True{}, same, h)
      E.cong2(U32, List<&2, U32>, List<&2, U32>, z => zs => z <> zs,
        x, y, xs, ys, P.token_eq(x, y, same), L.same_means_equal(xs, ys, tails))

def L.equal_is_the_same(a):
  match a:
    case Nil{}:
      {==}
    case x <> xs:
      %Equal.sym(Bool, U32.is_eq(x, x), True{}, P.token_refl(x)) : {S.same(xs, xs, _) == True{} : Bool}
      L.equal_is_the_same(xs)

# If the head matches, find returns that key. Otherwise it searches the tail.
def found_step(same: Bool, +k: Nat, +key: Nat, -rest: Maybe<&2, Nat>, -more: Bool,
    found: {L.says(S.found(same, k, rest), key) == True{} : Bool},
    ih: {L.says(rest, key) == True{} : Bool} -> {more == True{} : Bool}) ->
    {Bool.or(Bool.and(Nat.is_eq(k, key), same), more) == True{} : Bool}:
  match same:
    case True{}:
      P.or_left(Bool.and(Nat.is_eq(k, key), True{}), more, B.and_eq_true(Nat.is_eq(k, key), True{}, found, {==}))
    case False{}:
      P.or_right(Bool.and(Nat.is_eq(k, key), False{}), more, ih(found))

def L.found_states_are_right(states, tokens, key, found):
  match states:
    case Nil{}:
      found
    case S.Kept{k, own} <> rest:
      found_step(S.same(own, tokens, True{}), k, key, S.find(rest, tokens), L.holds(rest, key, tokens),
        found, h => L.found_states_are_right(rest, tokens, key, h))

def search_step(same: Bool, eq: Bool, -k: Nat, -rest: Maybe<&2, Nat>, -more: Bool,
    there: {Bool.or(Bool.and(eq, same), more) == True{} : Bool},
    ih: {more == True{} : Bool} -> {L.nobody(rest) == False{} : Bool}) ->
    {L.nobody(S.found(same, k, rest)) == False{} : Bool}:
  match same:
    case True{}:
      {==}
    case False{}:
      +e = eq
      ih(B.eq_true_of_or_eq_false_left(Bool.and(e, False{}), more, there, B.and_false(e)))

def L.states_are_found(states, tokens, key, there):
  match states:
    case Nil{}:
      P.impossible({True{} == False{} : Bool}, there)
    case S.Kept{k, own} <> rest:
      search_step(S.same(own, tokens, True{}), Nat.is_eq(k, key), k, S.find(rest, tokens), L.holds(rest, key, tokens),
        there, h => L.states_are_found(rest, tokens, key, h))

# The two filters use the very same decision for each key.
def stay_step(keep: Bool, +k: Nat, -tokens: List<&2, U32>, -rest: List<&2, S.State>, +rooms: List<&2, K.Room>,
    decision: {K.recalls(k, rooms) == keep : Bool}, ih: {L.all_recalled(rest, rooms) == True{} : Bool}) ->
    {L.all_recalled(S.stay_if(keep, S.Kept{k, tokens}, rest), rooms) == True{} : Bool}:
  match keep:
    case True{}:
      B.and_eq_true(K.recalls(k, rooms), L.all_recalled(rest, rooms), decision, ih)
    case False{}:
      ih

def L.only_recalled_states_stay(states, rooms):
  match states:
    case Nil{}:
      {==}
    case S.Kept{k, tokens} <> rest:
      stay_step(K.recalls(k, rooms), k, tokens, S.staying(rest, rooms), rooms, {==},
        L.only_recalled_states_stay(rest, rooms))

def go_step(keep: Bool, +k: Nat, -rest: List<&2, Nat>, +rooms: List<&2, K.Room>,
    decision: {K.recalls(k, rooms) == keep : Bool}, ih: {L.none_recalled(rest, rooms) == True{} : Bool}) ->
    {L.none_recalled(S.go_if(keep, k, rest), rooms) == True{} : Bool}:
  match keep:
    case True{}:
      ih
    case False{}:
      B.and_eq_true(Bool.not(K.recalls(k, rooms)), L.none_recalled(rest, rooms),
        Equal.cong(Bool, Bool, v => Bool.not(v), K.recalls(k, rooms), False{}, decision), ih)

def L.nothing_recalled_is_dismissed(states, rooms):
  match states:
    case Nil{}:
      {==}
    case S.Kept{k, _} <> rest:
      go_step(K.recalls(k, rooms), k, S.leaving(rest, rooms), rooms, {==},
        L.nothing_recalled_is_dismissed(rest, rooms))

def count_step(keep: Bool, -state: S.State, -k: Nat, stayed: List<&2, S.State>, -gone: List<&2, Nat>, -n: Nat,
    ih: {Nat.add(List.length(&2, S.State, stayed), List.length(&2, Nat, gone)) == n : Nat}) ->
    {Nat.add(List.length(&2, S.State, S.stay_if(keep, state, stayed)), List.length(&2, Nat, S.go_if(keep, k, gone))) == 1n+n : Nat}:
  match keep:
    case True{}:
      E.cong_succ(Nat.add(List.length(&2, S.State, stayed), List.length(&2, Nat, gone)), n, ih)
    case False{}:
      %ih : {Nat.add(List.length(&2, S.State, stayed), 1n+List.length(&2, Nat, gone)) == 1n+_ : Nat}
      P.add_succ(List.length(&2, S.State, stayed), List.length(&2, Nat, gone))

def L.every_state_stays_or_goes(states, rooms):
  match states:
    case Nil{}:
      {==}
    case S.Kept{k, tokens} <> rest:
      count_step(K.recalls(k, rooms), S.Kept{k, tokens}, k, S.staying(rest, rooms), S.leaving(rest, rooms),
        List.length(&2, S.State, rest), L.every_state_stays_or_goes(rest, rooms))

# Equal keys receive equal recall decisions. A match at the head therefore
# survives in the requested filter; a match in the tail survives either way.
def decision_at(+k: Nat, +key: Nat, -rooms: List<&2, K.Room>, -flag: Bool,
    same: {Nat.is_eq(k, key) == True{} : Bool}, decision: {K.recalls(key, rooms) == flag : Bool}) ->
    {flag == K.recalls(k, rooms) : Bool}:
  %decision : {_ == K.recalls(k, rooms) : Bool}
  %P.nat_eq(k, key, same) : {K.recalls(_, rooms) == K.recalls(k, rooms) : Bool}
  {==}

def stay_head(+k: Nat, -tokens: List<&2, U32>, -rest: List<&2, S.State>, -rooms: List<&2, K.Room>, +key: Nat,
    +same: {Nat.is_eq(k, key) == True{} : Bool}, recalled: {K.recalls(key, rooms) == True{} : Bool}) ->
    {L.has_key(S.stay_if(K.recalls(k, rooms), S.Kept{k, tokens}, rest), key) == True{} : Bool}:
  %decision_at(k, key, rooms, True{}, same, recalled) : {L.has_key(S.stay_if(_, S.Kept{k, tokens}, rest), key) == True{} : Bool}
  P.or_left(Nat.is_eq(k, key), L.has_key(rest, key), same)

def stay_tail(keep: Bool, k: Nat, -tokens: List<&2, U32>, -rest: List<&2, S.State>, key: Nat,
    ih: {L.has_key(rest, key) == True{} : Bool}) ->
    {L.has_key(S.stay_if(keep, S.Kept{k, tokens}, rest), key) == True{} : Bool}:
  match keep:
    case True{}:
      P.or_right(Nat.is_eq(k, key), L.has_key(rest, key), ih)
    case False{}:
      ih

def L.a_recalled_state_stays(states, rooms, key, there, recalled):
  match states:
    case Nil{}:
      there
    case S.Kept{k, tokens} <> rest:
      +h = recalled
      +tail = S.staying(rest, rooms)
      P.or_cases(Nat.is_eq(k, key), L.has_key(rest, key),
        {L.has_key(S.stay_if(K.recalls(k, rooms), S.Kept{k, tokens}, tail), key) == True{} : Bool}, there,
        same => stay_head(k, tokens, tail, rooms, key, same, h),
        more => stay_tail(K.recalls(k, rooms), k, tokens, tail, key, L.a_recalled_state_stays(rest, rooms, key, more, h)))

def go_head(+k: Nat, -rest: List<&2, Nat>, -rooms: List<&2, K.Room>, +key: Nat,
    +same: {Nat.is_eq(k, key) == True{} : Bool}, forgotten: {K.recalls(key, rooms) == False{} : Bool}) ->
    {L.is_among(S.go_if(K.recalls(k, rooms), k, rest), key) == True{} : Bool}:
  %decision_at(k, key, rooms, False{}, same, forgotten) : {L.is_among(S.go_if(_, k, rest), key) == True{} : Bool}
  P.or_left(Nat.is_eq(k, key), L.is_among(rest, key), same)

def go_tail(keep: Bool, k: Nat, -rest: List<&2, Nat>, key: Nat,
    ih: {L.is_among(rest, key) == True{} : Bool}) -> {L.is_among(S.go_if(keep, k, rest), key) == True{} : Bool}:
  match keep:
    case True{}:
      ih
    case False{}:
      P.or_right(Nat.is_eq(k, key), L.is_among(rest, key), ih)

def L.a_forgotten_state_goes(states, rooms, key, there, forgotten):
  match states:
    case Nil{}:
      there
    case S.Kept{k, _} <> rest:
      +h = forgotten
      +tail = S.leaving(rest, rooms)
      P.or_cases(Nat.is_eq(k, key), L.has_key(rest, key),
        {L.is_among(S.go_if(K.recalls(k, rooms), k, tail), key) == True{} : Bool}, there,
        same => go_head(k, tail, rooms, key, same, h),
        more => go_tail(K.recalls(k, rooms), k, tail, key, L.a_forgotten_state_goes(rest, rooms, key, more, h)))

# Neither fitting a budget nor removing a key can introduce a room.
def recall_tail(a: Bool, -b: Bool, -c: Bool, h: {Bool.or(a, b) == True{} : Bool},
    ih: {b == True{} : Bool} -> {c == True{} : Bool}) -> {Bool.or(a, c) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      ih(h)

def fit_before(fits: Bool, key: Nat, room: K.Room, -rest: List<&2, K.Room>, -later: List<&2, K.Room>,
    after: {K.recalls(key, K.keep_if(fits, room, later)) == True{} : Bool},
    ih: {K.recalls(key, later) == True{} : Bool} -> {K.recalls(key, rest) == True{} : Bool}) ->
    {K.recalls(key, room <> rest) == True{} : Bool}:
  match fits:
    case True{}:
      recall_tail(K.is_room(key, room), K.recalls(key, later), K.recalls(key, rest), after, ih)
    case False{}:
      P.impossible({K.recalls(key, room <> rest) == True{} : Bool}, after)

def L.fit_only_forgets(key, rooms, budget, after):
  match rooms:
    case Nil{}:
      after
    case K.Own{k, size} <> rest:
      +left = Nat.sub(budget, size)
      fit_before(Nat.is_le(size, budget), key, K.Own{k, size}, rest, K.fit(rest, left),
        after, h => L.fit_only_forgets(key, rest, left, h))

def without_before(same: Bool, key: Nat, room: K.Room, -rest: List<&2, K.Room>, -later: List<&2, K.Room>,
    after: {K.recalls(key, K.put_unless(same, room, later)) == True{} : Bool},
    ih: {K.recalls(key, later) == True{} : Bool} -> {K.recalls(key, rest) == True{} : Bool}) ->
    {K.recalls(key, room <> rest) == True{} : Bool}:
  match same:
    case True{}:
      P.or_right(K.is_room(key, room), K.recalls(key, rest), ih(after))
    case False{}:
      recall_tail(K.is_room(key, room), K.recalls(key, later), K.recalls(key, rest), after, ih)

def L.without_only_forgets(key, gone, rooms, after):
  match rooms:
    case Nil{}:
      after
    case room <> rest:
      without_before(K.is_room(gone, room), key, room, rest, K.without(gone, rest),
        after, h => L.without_only_forgets(key, gone, rest, h))

def L.kept_means_there(rooms, states, key, kept, recalled):
  match rooms:
    case Nil{}:
      P.impossible({L.has_key(states, key) == True{} : Bool}, recalled)
    case K.Own{k, _} <> rest:
      +h = kept
      +a = L.has_key(states, k)
      +b = L.all_kept(rest, states)
      P.or_cases(Nat.is_eq(key, k), K.recalls(key, rest), {L.has_key(states, key) == True{} : Bool}, recalled,
        same => E.subst(Nat, v => {L.has_key(states, v) == True{} : Bool}, k, key,
          Equal.sym(Nat, key, k, P.nat_eq(key, k, same)), B.eq_true_of_and_left(a, b, h)),
        more => L.kept_means_there(rest, states, key, B.eq_true_of_and_right(a, b, h), more))

# The invariant 'all_kept' survives either way of removing rooms.
def without_kept(same: Bool, -k: Nat, -size: Nat, -rest: List<&2, K.Room>, -states: List<&2, S.State>,
    head: {L.has_key(states, k) == True{} : Bool}, tail: {L.all_kept(rest, states) == True{} : Bool}) ->
    {L.all_kept(K.put_unless(same, K.Own{k, size}, rest), states) == True{} : Bool}:
  match same:
    case True{}:
      tail
    case False{}:
      %Equal.sym(Bool, L.has_key(states, k), True{}, head) : {Bool.and(_, L.all_kept(rest, states)) == True{} : Bool}
      tail

def L.less_is_kept_too(rooms, gone, states, kept):
  match rooms:
    case Nil{}:
      {==}
    case K.Own{k, size} <> rest:
      +h = kept
      +a = L.has_key(states, k)
      +b = L.all_kept(rest, states)
      without_kept(Nat.is_eq(gone, k), k, size, K.without(gone, rest), states, B.eq_true_of_and_left(a, b, h),
        L.less_is_kept_too(rest, gone, states, B.eq_true_of_and_right(a, b, h)))

def fit_kept(fits: Bool, -k: Nat, -size: Nat, -rest: List<&2, K.Room>, -states: List<&2, S.State>,
    head: {L.has_key(states, k) == True{} : Bool}, tail: {L.all_kept(rest, states) == True{} : Bool}) ->
    {L.all_kept(K.keep_if(fits, K.Own{k, size}, rest), states) == True{} : Bool}:
  match fits:
    case True{}:
      %Equal.sym(Bool, L.has_key(states, k), True{}, head) : {Bool.and(_, L.all_kept(rest, states)) == True{} : Bool}
      tail
    case False{}:
      {==}

def L.fewer_are_kept_too(rooms, budget, states, kept):
  match rooms:
    case Nil{}:
      {==}
    case K.Own{k, size} <> rest:
      +h = kept
      +a = L.has_key(states, k)
      +b = L.all_kept(rest, states)
      +left = Nat.sub(budget, size)
      fit_kept(Nat.is_le(size, budget), k, size, K.fit(rest, left), states, B.eq_true_of_and_left(a, b, h),
        L.fewer_are_kept_too(rest, left, states, B.eq_true_of_and_right(a, b, h)))

def L.more_states_keep_as_well(rooms, state, states, kept):
  match rooms state:
    case Nil{} _:
      {==}
    case K.Own{k, _} <> rest S.Kept{key, tokens}:
      +h = kept
      +a = L.has_key(states, k)
      +b = L.all_kept(rest, states)
      +s = {S.Kept{key, tokens} : S.State}
      B.and_eq_true(L.has_key(s <> states, k), L.all_kept(rest, s <> states),
        P.or_right(Nat.is_eq(key, k), a, B.eq_true_of_and_left(a, b, h)),
        L.more_states_keep_as_well(rest, s, states, B.eq_true_of_and_right(a, b, h)))

def L.staying_keeps_the_rooms(some, rooms, states, kept, recalled):
  match some:
    case Nil{}:
      {==}
    case K.Own{k, _} <> rest:
      +h = kept
      +r = recalled
      +a = L.has_key(states, k)
      +b = L.all_kept(rest, states)
      +c = K.recalls(k, rooms)
      +d = L.all_among(rest, rooms)
      +stayed = S.staying(states, rooms)
      B.and_eq_true(L.has_key(stayed, k), L.all_kept(rest, stayed),
        L.a_recalled_state_stays(states, rooms, k, B.eq_true_of_and_left(a, b, h), B.eq_true_of_and_left(c, d, r)),
        L.staying_keeps_the_rooms(rest, rooms, states, B.eq_true_of_and_right(a, b, h), B.eq_true_of_and_right(c, d, r)))

def L.all_are_among_themselves_and_more(some, room, rooms, among):
  match some:
    case Nil{}:
      {==}
    case K.Own{k, _} <> rest:
      +h = among
      +a = K.recalls(k, rooms)
      +b = L.all_among(rest, rooms)
      B.and_eq_true(K.recalls(k, room <> rooms), L.all_among(rest, room <> rooms),
        P.or_right(K.is_room(k, room), a, B.eq_true_of_and_left(a, b, h)),
        L.all_are_among_themselves_and_more(rest, room, rooms, B.eq_true_of_and_right(a, b, h)))

def L.all_are_among_themselves(rooms):
  match rooms:
    case Nil{}:
      {==}
    case K.Own{k, size} <> rest:
      +room = {K.Own{k, size} : K.Room}
      B.and_eq_true(K.recalls(k, room <> rest), L.all_among(rest, room <> rest),
        P.or_left(Nat.is_eq(k, k), K.recalls(k, rest), P.eq_refl(k)),
        L.all_are_among_themselves_and_more(rest, room, rest, L.all_are_among_themselves(rest)))

# Before fitting, put the request at the front and remove its old room.
# A cache hit supplies the head witness; a miss creates it.
def L.remembering_keeps_the_rooms(known, key, size, tokens, rooms, states, budget, kept, truly):
  match known:
    case True{}:
      +h = kept
      +rest = K.without(key, rooms)
      recalled = Equal.sym(Bool, True{}, K.recalls(key, rooms), truly)
      head = L.kept_means_there(rooms, states, key, h, recalled)
      tail = L.less_is_kept_too(rooms, key, states, h)
      L.fewer_are_kept_too(K.Own{key, size} <> rest, budget, states,
        B.and_eq_true(L.has_key(states, key), L.all_kept(rest, states), head, tail))
    case False{}:
      +rest = K.without(key, rooms)
      +state = {S.Kept{key, tokens} : S.State}
      +added = {state <> states : List<&2, S.State>}
      head = P.or_left(Nat.is_eq(key, key), L.has_key(states, key), P.eq_refl(key))
      tail = L.more_states_keep_as_well(rest, state, states, L.less_is_kept_too(rooms, key, states, kept))
      L.fewer_are_kept_too(K.Own{key, size} <> rest, budget, added,
        B.and_eq_true(L.has_key(added, key), L.all_kept(rest, added), head, tail))

def L.the_memory_stays_in_step(known, key, size, tokens, rooms, states, next, budget, before, truly):
  +after = K.remember(key, size, rooms, budget)
  +added = S.with_new(known, key, tokens, states)
  +stayed = S.staying(added, after)
  kept = B.eq_true_of_and_left(L.all_kept(rooms, states), L.all_recalled(states, rooms), before)
  covered = L.remembering_keeps_the_rooms(known, key, size, tokens, rooms, states, budget, kept, truly)
  B.and_eq_true(L.all_kept(after, stayed), L.all_recalled(stayed, after),
    L.staying_keeps_the_rooms(after, after, added, covered, L.all_are_among_themselves(after)),
    L.only_recalled_states_stay(added, after))

# Freshness is a strict bound, independent of whether a state is evicted.
def L.the_next_key_is_new(states, next, older):
  match states:
    case Nil{}:
      {==}
    case S.Kept{k, _} <> rest:
      +h = older
      +a = Nat.is_lt(k, next)
      +b = L.all_older(rest, next)
      head = P.lt_not_eq(Nat.cmp(k, next), B.eq_true_of_and_left(a, b, h))
      tail = L.the_next_key_is_new(rest, next, B.eq_true_of_and_right(a, b, h))
      E.cong2(Bool, Bool, Bool, x => y => Bool.or(x, y), Nat.is_eq(k, next), False{},
        L.has_key(rest, next), False{}, head, tail)

def older_step(keep: Bool, +k: Nat, -tokens: List<&2, U32>, -rest: List<&2, S.State>, +next: Nat,
    head: {Nat.is_lt(k, next) == True{} : Bool}, tail: {L.all_older(rest, next) == True{} : Bool}) ->
    {L.all_older(S.stay_if(keep, S.Kept{k, tokens}, rest), next) == True{} : Bool}:
  match keep:
    case True{}:
      B.and_eq_true(Nat.is_lt(k, next), L.all_older(rest, next), head, tail)
    case False{}:
      tail

def L.staying_ones_are_older(states, rooms, next, older):
  match states:
    case Nil{}:
      {==}
    case S.Kept{k, tokens} <> rest:
      +h = older
      +a = Nat.is_lt(k, next)
      +b = L.all_older(rest, next)
      older_step(K.recalls(k, rooms), k, tokens, S.staying(rest, rooms), next, B.eq_true_of_and_left(a, b, h),
        L.staying_ones_are_older(rest, rooms, next, B.eq_true_of_and_right(a, b, h)))

def L.older_than_a_later_one(states, next, older):
  match states:
    case Nil{}:
      {==}
    case S.Kept{k, _} <> rest:
      +h = older
      +a = Nat.is_lt(k, next)
      +b = L.all_older(rest, next)
      B.and_eq_true(Nat.is_lt(k, 1n+next), L.all_older(rest, 1n+next),
        P.lt_next(k, next, B.eq_true_of_and_left(a, b, h)),
        L.older_than_a_later_one(rest, next, B.eq_true_of_and_right(a, b, h)))

def L.keys_stay_new(known, key, size, tokens, rooms, states, next, budget, before, new_or_known):
  match known:
    case True{}:
      L.staying_ones_are_older(states, K.remember(key, size, rooms, budget), next, before)
    case False{}:
      same = P.nat_eq(key, next, new_or_known)
      head = E.subst(Nat, k => {Nat.is_lt(k, 1n+next) == True{} : Bool}, next, key,
        Equal.sym(Nat, key, next, same), P.lt_succ(next))
      tail = L.older_than_a_later_one(states, next, before)
      L.staying_ones_are_older(S.Kept{key, tokens} <> states, K.remember(key, size, rooms, budget), 1n+next,
        B.and_eq_true(Nat.is_lt(key, 1n+next), L.all_older(states, 1n+next), head, tail))
