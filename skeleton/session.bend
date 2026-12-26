import Base
import ./kernel.bend as K

# What the queue does between the kernel and the machine: which state a request
# has, what is remembered after it, a pass as numbers for the machine, and how
# the tokens of a request are put together. Laws: session_laws.bend

# ---------------------------------------------------------------------------
# Remembered states
# ---------------------------------------------------------------------------
type State is Data:
  Kept{key: Nat, tokens: List<&2, U32>}

# `next` is a key that no state has had.
type Memory is Data:
  Holds{rooms: List<&2, K.Room>, states: List<&2, State>, next: Nat}

def same(a: List<&2, U32>, b: List<&2, U32>, so_far: Bool) -> Bool:
  match a b so_far:
    case Nil{} Nil{} yes:
      yes
    case Con{x, xs} Con{y, ys} True{}:
      same(xs, ys, U32.is_eq(x, y))
    case _ _ _:
      False{}

def found(yes: Bool, key: Nat, rest: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match yes:
    case True{}:
      Some{key}
    case False{}:
      rest

# The key of the state with these tokens.
def find(states: List<&2, State>, +tokens: List<&2, U32>) -> Maybe<&2, Nat>:
  match states:
    case Nil{}:
      None{}
    case Kept{key, own} <> rest:
      found(same(own, tokens, True{}), key, find(rest, tokens))

def with_new(known: Bool, key: Nat, tokens: List<&2, U32>, states: List<&2, State>) -> List<&2, State>:
  match known:
    case True{}:
      states
    case False{}:
      Kept{key, tokens} <> states

def stay_if(stays: Bool, state: State, rest: List<&2, State>) -> List<&2, State>:
  match stays:
    case True{}:
      state <> rest
    case False{}:
      rest

# The states that the kernel keeps, and the keys of the others.
def staying(states: List<&2, State>, +rooms: List<&2, K.Room>) -> List<&2, State>:
  match states:
    case Nil{}:
      Nil{}
    case Kept{+key, tokens} <> rest:
      stay_if(K.recalls(key, rooms), Kept{key, tokens}, staying(rest, rooms))

def go_if(stays: Bool, key: Nat, rest: List<&2, Nat>) -> List<&2, Nat>:
  match stays:
    case True{}:
      rest
    case False{}:
      key <> rest

def leaving(states: List<&2, State>, +rooms: List<&2, K.Room>) -> List<&2, Nat>:
  match states:
    case Nil{}:
      Nil{}
    case Kept{+key, _} <> rest:
      go_if(K.recalls(key, rooms), key, leaving(rest, rooms))

def next_after(known: Bool, next: Nat) -> Nat:
  match known:
    case True{}:
      next
    case False{}:
      1n+next

# After a run: the state is the latest, and what no longer fits goes.
def admit(+known: Bool, +key: Nat, size: Nat, tokens: List<&2, U32>, rooms: List<&2, K.Room>, states: List<&2, State>, next: Nat, budget: Nat) -> Memory:
  +after = K.remember(key, size, rooms, budget)
  Holds{after, staying(with_new(known, key, tokens, states), after), next_after(known, next)}

def dismiss(known: Bool, +key: Nat, size: Nat, tokens: List<&2, U32>, rooms: List<&2, K.Room>, states: List<&2, State>, budget: Nat) -> List<&2, Nat>:
  leaving(with_new(known, key, tokens, states), K.remember(key, size, rooms, budget))

# ---------------------------------------------------------------------------
# A pass as one row of numbers, each part with its count first
# ---------------------------------------------------------------------------
def turns_row(xs: List<&2, K.Turn>, rest: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      rest
    case K.Put{row, rows, place} <> more:
      row <> rows <> place <> turns_row(more, rest)

def looks_row(xs: List<&2, K.Look>, rest: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      rest
    case K.See{row, rows, near, far, band} <> more:
      row <> rows <> near <> far <> band <> looks_row(more, rest)

def turns_part(+xs: List<&2, K.Turn>, rest: List<&2, Nat>) -> List<&2, Nat>:
  List.length(&2, K.Turn, xs) <> turns_row(xs, rest)

def looks_part(+xs: List<&2, K.Look>, rest: List<&2, Nat>) -> List<&2, Nat>:
  List.length(&2, K.Look, xs) <> looks_row(xs, rest)

def plain_part(+xs: List<&2, Nat>, rest: List<&2, Nat>) -> List<&2, Nat>:
  List.length(&2, Nat, xs) <> List.append(&2, Nat, xs, rest)

# `beats` has a number for each layer, and `wide` is how many logits each reading needs.
def score(pass: K.Pass, beats: List<&2, Nat>, wide: Nat) -> List<&2, Nat>:
  match pass:
    case K.Do{turns, full, sliding, reads, kept}:
      kept <> wide <> plain_part(beats, turns_part(turns, looks_part(full, looks_part(sliding, plain_part(reads, Nil{})))))

# As the machine reads a layer: 1 for a sliding one, and 2 more if only the answers are computed.
def beat_code(beat: K.Beat) -> Nat:
  match beat:
    case K.Every{K.Full{}}:
      0n
    case K.Every{K.Sliding{}}:
      1n
    case K.Answers{K.Full{}}:
      2n
    case K.Answers{K.Sliding{}}:
      3n

def beat_codes(beats: List<&2, K.Beat>) -> List<&2, Nat>:
  match beats:
    case Nil{}:
      Nil{}
    case beat <> rest:
      beat_code(beat) <> beat_codes(rest)

def words(xs: List<&2, Nat>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case x <> rest:
      U32.from_nat(x) <> words(rest)

# ---------------------------------------------------------------------------
# The tokens of a request
# ---------------------------------------------------------------------------
def lengths(xs: List<&2, List<&2, U32>>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case x <> rest:
      List.length(&2, U32, x) <> lengths(rest)

def flat(xs: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case x <> rest:
      List.append(&2, U32, x, flat(rest))

# The rows of a pass: the state only if it is not remembered.
def rows_of(known: Bool, state: List<&2, U32>, questions: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match known:
    case True{}:
      flat(questions)
    case False{}:
      List.append(&2, U32, state, flat(questions))

def common_if(same: Bool, n: Nat) -> Nat:
  match same:
    case True{}:
      1n+n
    case False{}:
      0n

# How many tokens a and b have in common at the start.
def common(a: List<&2, U32>, b: List<&2, U32>) -> Nat:
  match a b:
    case Con{x, xs} Con{y, ys}:
      common_if(U32.is_eq(x, y), common(xs, ys))
    case _ _:
      0n

# The end of the state can join with the start of a question. Share only what is the same in all.
def shared(all: List<&2, List<&2, U32>>, +first: List<&2, U32>) -> Nat:
  match all:
    case Nil{}:
      List.length(&2, U32, first)
    case ids <> rest:
      Nat.min(common(first, ids), shared(rest, first))

def after_shared(all: List<&2, List<&2, U32>>, +n: Nat, +tail: List<&2, U32>) -> List<&2, List<&2, U32>>:
  match all:
    case Nil{}:
      Nil{}
    case ids <> rest:
      List.append(&2, U32, List.drop(&2, U32, ids, n), tail) <> after_shared(rest, n, tail)

# ---------------------------------------------------------------------------
# The logits of a request, `wide` for each question. Each needs as many as it has answers.
# ---------------------------------------------------------------------------
def widest(counts: List<&2, Nat>) -> Nat:
  match counts:
    case Nil{}:
      0n
    case +count <> rest:
      Nat.max(count, widest(rest))

def logit_rows(counts: List<&2, Nat>, +logits: List<&2, U32>, +wide: Nat) -> List<&2, List<&2, U32>>:
  match counts:
    case Nil{}:
      Nil{}
    case count <> rest:
      List.take(&2, U32, logits, count) <> logit_rows(rest, List.drop(&2, U32, logits, wide), wide)
