# What session.bend promises about remembered states, passes and tokens.
#
# NOT promised here: that the machine keeps the memory of a state under its key,
# or reads the row of numbers as the protocol specifies.

import Base
import ./kernel.bend as K
import ./session.bend as S

# --- Words for the laws -------------------------------------------------------

# Is there a state with this key and these tokens?
def holds(states: List<&2, S.State>, +key: Nat, +tokens: List<&2, U32>) -> Bool:
  match states:
    case Nil{}:
      False{}
    case S.Kept{k, own} <> rest:
      Bool.or(Bool.and(Nat.is_eq(k, key), S.same(own, tokens, True{})), holds(rest, key, tokens))

def says(found: Maybe<&2, Nat>, +key: Nat) -> Bool:
  match found:
    case None{}:
      False{}
    case Some{k}:
      Nat.is_eq(k, key)

def nobody(found: Maybe<&2, Nat>) -> Bool:
  match found:
    case None{}:
      True{}
    case Some{_}:
      False{}

# Is every state one that the kernel remembers?
def all_recalled(states: List<&2, S.State>, +rooms: List<&2, K.Room>) -> Bool:
  match states:
    case Nil{}:
      True{}
    case S.Kept{key, _} <> rest:
      Bool.and(K.recalls(key, rooms), all_recalled(rest, rooms))

def none_recalled(keys: List<&2, Nat>, +rooms: List<&2, K.Room>) -> Bool:
  match keys:
    case Nil{}:
      True{}
    case key <> rest:
      Bool.and(Bool.not(K.recalls(key, rooms)), none_recalled(rest, rooms))

def has_key(states: List<&2, S.State>, +key: Nat) -> Bool:
  match states:
    case Nil{}:
      False{}
    case S.Kept{k, _} <> rest:
      Bool.or(Nat.is_eq(k, key), has_key(rest, key))

def is_among(keys: List<&2, Nat>, +key: Nat) -> Bool:
  match keys:
    case Nil{}:
      False{}
    case k <> rest:
      Bool.or(Nat.is_eq(k, key), is_among(rest, key))

# Does every key that the kernel remembers have a state?
def all_kept(rooms: List<&2, K.Room>, +states: List<&2, S.State>) -> Bool:
  match rooms:
    case Nil{}:
      True{}
    case K.Own{key, _} <> rest:
      Bool.and(has_key(states, key), all_kept(rest, states))

# Does the kernel recall every key of these?
def all_among(some: List<&2, K.Room>, +rooms: List<&2, K.Room>) -> Bool:
  match some:
    case Nil{}:
      True{}
    case K.Own{key, _} <> rest:
      Bool.and(K.recalls(key, rooms), all_among(rest, rooms))

# Is every state older than the next key?
def all_older(states: List<&2, S.State>, +next: Nat) -> Bool:
  match states:
    case Nil{}:
      True{}
    case S.Kept{key, _} <> rest:
      Bool.and(Nat.is_lt(key, next), all_older(rest, next))

def in_step(memory: S.Memory) -> Bool:
  match memory:
    case S.Holds{+rooms, +states, _}:
      Bool.and(all_kept(rooms, states), all_recalled(states, rooms))

def is_older(memory: S.Memory) -> Bool:
  match memory:
    case S.Holds{_, states, next}:
      all_older(states, next)

# The worker protocol: a count, and then so many turns, looks or numbers.
type Turns is Data:
  TurnsAnd{turns: List<&2, K.Turn>, rest: List<&2, Nat>}

type Looks is Data:
  LooksAnd{looks: List<&2, K.Look>, rest: List<&2, Nat>}

type Plain is Data:
  PlainAnd{xs: List<&2, Nat>, rest: List<&2, Nat>}

def one_turn(turn: K.Turn, more: Turns) -> Turns:
  match more:
    case TurnsAnd{turns, rest}:
      TurnsAnd{turn <> turns, rest}

def read_turns(n: Nat, row: List<&2, Nat>) -> Turns:
  match n row:
    case 0n rest:
      TurnsAnd{Nil{}, rest}
    case 1n+m a <> b <> c <> rest:
      one_turn(K.Put{a, b, c}, read_turns(m, rest))
    case 1n+_ _:
      TurnsAnd{Nil{}, Nil{}}

def one_look(look: K.Look, more: Looks) -> Looks:
  match more:
    case LooksAnd{looks, rest}:
      LooksAnd{look <> looks, rest}

def read_looks(n: Nat, row: List<&2, Nat>) -> Looks:
  match n row:
    case 0n rest:
      LooksAnd{Nil{}, rest}
    case 1n+m a <> b <> c <> d <> e <> rest:
      one_look(K.See{a, b, c, d, e}, read_looks(m, rest))
    case 1n+_ _:
      LooksAnd{Nil{}, Nil{}}

def one_plain(x: Nat, more: Plain) -> Plain:
  match more:
    case PlainAnd{xs, rest}:
      PlainAnd{x <> xs, rest}

def read_plain(n: Nat, row: List<&2, Nat>) -> Plain:
  match n row:
    case 0n rest:
      PlainAnd{Nil{}, rest}
    case 1n+m x <> rest:
      one_plain(x, read_plain(m, rest))
    case 1n+_ Nil{}:
      PlainAnd{Nil{}, Nil{}}

def turns_after(row: List<&2, Nat>) -> Turns:
  match row:
    case n <> rest:
      read_turns(n, rest)
    case Nil{}:
      TurnsAnd{Nil{}, Nil{}}

def looks_after(row: List<&2, Nat>) -> Looks:
  match row:
    case n <> rest:
      read_looks(n, rest)
    case Nil{}:
      LooksAnd{Nil{}, Nil{}}

def plain_after(row: List<&2, Nat>) -> Plain:
  match row:
    case n <> rest:
      read_plain(n, rest)
    case Nil{}:
      PlainAnd{Nil{}, Nil{}}

type Score is Data:
  Scored{pass: K.Pass, beats: List<&2, Nat>, wide: Nat}

def with_reads(reads: Plain, turns: List<&2, K.Turn>, full: List<&2, K.Look>, sliding: List<&2, K.Look>, kept: Nat, beats: List<&2, Nat>, wide: Nat) -> Score:
  match reads:
    case PlainAnd{xs, _}:
      Scored{K.Do{turns, full, sliding, xs, kept}, beats, wide}

def with_sliding(sliding: Looks, turns: List<&2, K.Turn>, full: List<&2, K.Look>, kept: Nat, beats: List<&2, Nat>, wide: Nat) -> Score:
  match sliding:
    case LooksAnd{looks, rest}:
      with_reads(plain_after(rest), turns, full, looks, kept, beats, wide)

def with_full(full: Looks, turns: List<&2, K.Turn>, kept: Nat, beats: List<&2, Nat>, wide: Nat) -> Score:
  match full:
    case LooksAnd{looks, rest}:
      with_sliding(looks_after(rest), turns, looks, kept, beats, wide)

def with_turns(turns: Turns, kept: Nat, beats: List<&2, Nat>, wide: Nat) -> Score:
  match turns:
    case TurnsAnd{xs, rest}:
      with_full(looks_after(rest), xs, kept, beats, wide)

def with_beats(beats: Plain, kept: Nat, wide: Nat) -> Score:
  match beats:
    case PlainAnd{xs, rest}:
      with_turns(turns_after(rest), kept, xs, wide)

def read_score(row: List<&2, Nat>) -> Score:
  match row:
    case kept <> wide <> rest:
      with_beats(plain_after(rest), kept, wide)
    case _:
      Scored{K.Do{Nil{}, Nil{}, Nil{}, Nil{}, 0n}, Nil{}, 0n}

def read_beat(code: Nat) -> K.Beat:
  match code:
    case 0n:
      K.Every{K.Full{}}
    case 1n:
      K.Every{K.Sliding{}}
    case 2n:
      K.Answers{K.Full{}}
    case _:
      K.Answers{K.Sliding{}}

def back(xs: List<&2, U32>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case x <> rest:
      U32.to_nat(x) <> back(rest)

def all_below(xs: List<&2, Nat>, +top: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case x <> rest:
      Bool.and(Nat.is_lt(x, top), all_below(rest, top))

# Each with something put before it, or after it.
def all_after(+start: List<&2, U32>, xs: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      Nil{}
    case x <> rest:
      List.append(&2, U32, start, x) <> all_after(start, rest)

def all_before(xs: List<&2, List<&2, U32>>, +tail: List<&2, U32>) -> List<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      Nil{}
    case x <> rest:
      List.append(&2, U32, x, tail) <> all_before(rest, tail)

def all_start_alike(xs: List<&2, List<&2, U32>>, +first: List<&2, U32>, +n: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case x <> rest:
      Bool.and(S.same(List.take(&2, U32, x, n), List.take(&2, U32, first, n), True{}), all_start_alike(rest, first, n))

def all_long(rows: List<&2, List<&2, U32>>, +n: Nat) -> Bool:
  match rows:
    case Nil{}:
      True{}
    case row <> rest:
      Bool.and(Nat.is_eq(List.length(&2, U32, row), n), all_long(rest, n))

def each_taken(counts: List<&2, Nat>, rows: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match counts rows:
    case count <> more row <> rest:
      List.take(&2, U32, row, count) <> each_taken(more, rest)
    case _ _:
      Nil{}

def none_wider(counts: List<&2, Nat>, +top: Nat) -> Bool:
  match counts:
    case Nil{}:
      True{}
    case count <> rest:
      Bool.and(Nat.is_le(count, top), none_wider(rest, top))

# --- A remembered state is the state of the request ---------------------------

law same_means_equal:
  for +a: List<&2, U32>
  for +b: List<&2, U32>
  for yes: {S.same(a, b, True{}) == True{} : Bool}
  {a == b : List<&2, U32>}

law equal_is_the_same:
  for +a: List<&2, U32>
  {S.same(a, a, True{}) == True{} : Bool}

# If a state is found, its tokens are those of the request.
law found_states_are_right:
  for +states: List<&2, S.State>
  for +tokens: List<&2, U32>
  for +key: Nat
  for found: {says(S.find(states, tokens), key) == True{} : Bool}
  {holds(states, key, tokens) == True{} : Bool}

# A state that is there is found.
law states_are_found:
  for +states: List<&2, S.State>
  for +tokens: List<&2, U32>
  for +key: Nat
  for there: {holds(states, key, tokens) == True{} : Bool}
  {nobody(S.find(states, tokens)) == False{} : Bool}

# --- The kernel and the machine remember the same -----------------------------

law only_recalled_states_stay:
  for +states: List<&2, S.State>
  for +rooms: List<&2, K.Room>
  {all_recalled(S.staying(states, rooms), rooms) == True{} : Bool}

# The machine never forgets a state that the kernel still remembers.
law nothing_recalled_is_dismissed:
  for +states: List<&2, S.State>
  for +rooms: List<&2, K.Room>
  {none_recalled(S.leaving(states, rooms), rooms) == True{} : Bool}

# Each state stays or goes: none is left behind in the memory of the machine.
law every_state_stays_or_goes:
  for +states: List<&2, S.State>
  for +rooms: List<&2, K.Room>
  {Nat.add(List.length(&2, S.State, S.staying(states, rooms)), List.length(&2, Nat, S.leaving(states, rooms))) == List.length(&2, S.State, states) : Nat}

law a_recalled_state_stays:
  for +states: List<&2, S.State>
  for +rooms: List<&2, K.Room>
  for +key: Nat
  for there: {has_key(states, key) == True{} : Bool}
  for recalled: {K.recalls(key, rooms) == True{} : Bool}
  {has_key(S.staying(states, rooms), key) == True{} : Bool}

law a_forgotten_state_goes:
  for +states: List<&2, S.State>
  for +rooms: List<&2, K.Room>
  for +key: Nat
  for there: {has_key(states, key) == True{} : Bool}
  for forgotten: {K.recalls(key, rooms) == False{} : Bool}
  {is_among(S.leaving(states, rooms), key) == True{} : Bool}

# --- The memory as a whole, after any request ---------------------------------

# A key that is remembered later was the latest one, or was remembered before.
law fit_only_forgets:
  for +key: Nat
  for +rooms: List<&2, K.Room>
  for +budget: Nat
  for after: {K.recalls(key, K.fit(rooms, budget)) == True{} : Bool}
  {K.recalls(key, rooms) == True{} : Bool}

law without_only_forgets:
  for +key: Nat
  for +gone: Nat
  for +rooms: List<&2, K.Room>
  for after: {K.recalls(key, K.without(gone, rooms)) == True{} : Bool}
  {K.recalls(key, rooms) == True{} : Bool}

law kept_means_there:
  for +rooms: List<&2, K.Room>
  for +states: List<&2, S.State>
  for +key: Nat
  for kept: {all_kept(rooms, states) == True{} : Bool}
  for recalled: {K.recalls(key, rooms) == True{} : Bool}
  {has_key(states, key) == True{} : Bool}

law less_is_kept_too:
  for +rooms: List<&2, K.Room>
  for +gone: Nat
  for +states: List<&2, S.State>
  for kept: {all_kept(rooms, states) == True{} : Bool}
  {all_kept(K.without(gone, rooms), states) == True{} : Bool}

law fewer_are_kept_too:
  for +rooms: List<&2, K.Room>
  for +budget: Nat
  for +states: List<&2, S.State>
  for kept: {all_kept(rooms, states) == True{} : Bool}
  {all_kept(K.fit(rooms, budget), states) == True{} : Bool}

law more_states_keep_as_well:
  for +rooms: List<&2, K.Room>
  for +state: S.State
  for +states: List<&2, S.State>
  for kept: {all_kept(rooms, states) == True{} : Bool}
  {all_kept(rooms, state <> states) == True{} : Bool}

# The kernel recalls a key only if the machine has the state.
law staying_keeps_the_rooms:
  for +some: List<&2, K.Room>
  for +rooms: List<&2, K.Room>
  for +states: List<&2, S.State>
  for kept: {all_kept(some, states) == True{} : Bool}
  for recalled: {all_among(some, rooms) == True{} : Bool}
  {all_kept(some, S.staying(states, rooms)) == True{} : Bool}

law all_are_among_themselves_and_more:
  for +some: List<&2, K.Room>
  for +room: K.Room
  for +rooms: List<&2, K.Room>
  for among: {all_among(some, rooms) == True{} : Bool}
  {all_among(some, room <> rooms) == True{} : Bool}

law all_are_among_themselves:
  for +rooms: List<&2, K.Room>
  {all_among(rooms, rooms) == True{} : Bool}

law remembering_keeps_the_rooms:
  for +known: Bool
  for +key: Nat
  for +size: Nat
  for +tokens: List<&2, U32>
  for +rooms: List<&2, K.Room>
  for +states: List<&2, S.State>
  for +budget: Nat
  for kept: {all_kept(rooms, states) == True{} : Bool}
  for truly: {known == K.recalls(key, rooms) : Bool}
  {all_kept(K.remember(key, size, rooms, budget), S.with_new(known, key, tokens, states)) == True{} : Bool}

# After any request, the kernel and the machine still remember the same states.
law the_memory_stays_in_step:
  for +known: Bool
  for +key: Nat
  for +size: Nat
  for +tokens: List<&2, U32>
  for +rooms: List<&2, K.Room>
  for +states: List<&2, S.State>
  for +next: Nat
  for +budget: Nat
  for before: {in_step(S.Holds{rooms, states, next}) == True{} : Bool}
  for truly: {known == K.recalls(key, rooms) : Bool}
  {in_step(S.admit(known, key, size, tokens, rooms, states, next, budget)) == True{} : Bool}

# A new key is really new.
law the_next_key_is_new:
  for +states: List<&2, S.State>
  for +next: Nat
  for older: {all_older(states, next) == True{} : Bool}
  {has_key(states, next) == False{} : Bool}

law staying_ones_are_older:
  for +states: List<&2, S.State>
  for +rooms: List<&2, K.Room>
  for +next: Nat
  for older: {all_older(states, next) == True{} : Bool}
  {all_older(S.staying(states, rooms), next) == True{} : Bool}

law older_than_a_later_one:
  for +states: List<&2, S.State>
  for +next: Nat
  for older: {all_older(states, next) == True{} : Bool}
  {all_older(states, 1n+next) == True{} : Bool}

law keys_stay_new:
  for +known: Bool
  for +key: Nat
  for +size: Nat
  for +tokens: List<&2, U32>
  for +rooms: List<&2, K.Room>
  for +states: List<&2, S.State>
  for +next: Nat
  for +budget: Nat
  for before: {all_older(states, next) == True{} : Bool}
  for new_or_known: {Bool.or(known, Nat.is_eq(key, next)) == True{} : Bool}
  {is_older(S.admit(known, key, size, tokens, rooms, states, next, budget)) == True{} : Bool}

# --- The machine reads what the kernel decided --------------------------------

law turns_are_read_back:
  for +xs: List<&2, K.Turn>
  for +rest: List<&2, Nat>
  {read_turns(List.length(&2, K.Turn, xs), S.turns_row(xs, rest)) == TurnsAnd{xs, rest} : Turns}

law looks_are_read_back:
  for +xs: List<&2, K.Look>
  for +rest: List<&2, Nat>
  {read_looks(List.length(&2, K.Look, xs), S.looks_row(xs, rest)) == LooksAnd{xs, rest} : Looks}

law numbers_are_read_back:
  for +xs: List<&2, Nat>
  for +rest: List<&2, Nat>
  {read_plain(List.length(&2, Nat, xs), List.append(&2, Nat, xs, rest)) == PlainAnd{xs, rest} : Plain}

law the_whole_score_is_read_back:
  for +pass: K.Pass
  for +beats: List<&2, Nat>
  for +wide: Nat
  {read_score(S.score(pass, beats, wide)) == Scored{pass, beats, wide} : Score}

law beats_are_read_back:
  for +beat: K.Beat
  {read_beat(S.beat_code(beat)) == beat : K.Beat}

# --- No token is lost, and none is added --------------------------------------

law length_of_joined:
  for +a: List<&2, U32>
  for +b: List<&2, U32>
  {List.length(&2, U32, List.append(&2, U32, a, b)) == Nat.add(List.length(&2, U32, a), List.length(&2, U32, b)) : Nat}

law flat_length:
  for +questions: List<&2, List<&2, U32>>
  {List.length(&2, U32, S.flat(questions)) == K.total(S.lengths(questions)) : Nat}

# The machine gets as many tokens as the kernel planned rows.
law a_row_for_each_token:
  for +known: Bool
  for +state: List<&2, U32>
  for +questions: List<&2, List<&2, U32>>
  {List.length(&2, U32, S.rows_of(known, state, questions)) == Nat.add(Bool.pick(Nat, known, 0n, List.length(&2, U32, state)), K.total(S.lengths(questions))) : Nat}

law up_to_common_they_are_alike:
  for +a: List<&2, U32>
  for +b: List<&2, U32>
  for +n: Nat
  for few: {Nat.is_le(n, S.common(a, b)) == True{} : Bool}
  {List.take(&2, U32, b, n) == List.take(&2, U32, a, n) : List<&2, U32>}

law take_and_drop:
  for +xs: List<&2, U32>
  for +n: Nat
  {List.append(&2, U32, List.take(&2, U32, xs, n), List.drop(&2, U32, xs, n)) == xs : List<&2, U32>}

law joining_is_associative:
  for +a: List<&2, U32>
  for +b: List<&2, U32>
  for +c: List<&2, U32>
  {List.append(&2, U32, List.append(&2, U32, a, b), c) == List.append(&2, U32, a, List.append(&2, U32, b, c)) : List<&2, U32>}

# What is shared, and then what is not, is what the tokenizer gave for each question.
law state_and_question_are_the_text_up_to:
  for +all: List<&2, List<&2, U32>>
  for +first: List<&2, U32>
  for +tail: List<&2, U32>
  for +n: Nat
  for few: {Nat.is_le(n, S.shared(all, first)) == True{} : Bool}
  {all_after(List.take(&2, U32, first, n), S.after_shared(all, n, tail)) == all_before(all, tail) : List<&2, List<&2, U32>>}

law state_and_question_are_the_text:
  for +all: List<&2, List<&2, U32>>
  for +first: List<&2, U32>
  for +tail: List<&2, U32>
  {all_after(List.take(&2, U32, first, S.shared(all, first)), S.after_shared(all, S.shared(all, first), tail)) == all_before(all, tail) : List<&2, List<&2, U32>>}

# --- Each question is answered from its own logits ----------------------------

law no_question_is_wider:
  for +counts: List<&2, Nat>
  for +low: Nat
  for +count: Nat
  for bound: {none_wider(counts, low) == True{} : Bool}
  {none_wider(counts, Nat.max(count, low)) == True{} : Bool}

law the_widest_is_wide_enough:
  for +counts: List<&2, Nat>
  {none_wider(counts, S.widest(counts)) == True{} : Bool}

law take_from_the_first:
  for +a: List<&2, U32>
  for +b: List<&2, U32>
  for +n: Nat
  for enough: {Nat.is_le(n, List.length(&2, U32, a)) == True{} : Bool}
  {List.take(&2, U32, List.append(&2, U32, a, b), n) == List.take(&2, U32, a, n) : List<&2, U32>}

law drop_the_first:
  for +a: List<&2, U32>
  for +b: List<&2, U32>
  {List.drop(&2, U32, List.append(&2, U32, a, b), List.length(&2, U32, a)) == b : List<&2, U32>}

law each_question_has_its_own_logits:
  for +counts: List<&2, Nat>
  for +rows: List<&2, List<&2, U32>>
  for +wide: Nat
  for as_many: {Nat.is_eq(List.length(&2, Nat, counts), List.length(&2, List<&2, U32>, rows)) == True{} : Bool}
  for long: {all_long(rows, wide) == True{} : Bool}
  for fits: {none_wider(counts, wide) == True{} : Bool}
  {S.logit_rows(counts, S.flat(rows), wide) == each_taken(counts, rows) : List<&2, List<&2, U32>>}
