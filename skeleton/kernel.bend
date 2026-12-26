import Base

# The skeleton of the bison-1 runtime. It owns every decision and never sees
# text, weights or activations: only lengths, keys and probabilities. The host
# carries out what it is told (tokenize, multiply, reply) and decides nothing.
#
# A pass runs rows of tokens through the model. The state (the "prefix") comes
# first, then each question. Positions of the prefix start at 0. Every question
# starts right after the prefix, as if it were the only one.

# ---------------------------------------------------------------------------
# Attention: who sees whom.
#
# The rows [row, row + rows) of this pass look at the last `far` tokens of the
# remembered prefix, and at the rows [near, row + rows) of this pass.
# `band` = 0: they see all of these. Otherwise only tokens at their own place
# or before it, and fewer than `band` places back.
# ---------------------------------------------------------------------------
type Look is Data:
  See{row: Nat, rows: Nat, near: Nat, far: Nat, band: Nat}

# Rows of this pass, and the place of the first one in the text.
type Turn is Data:
  Put{row: Nat, rows: Nat, place: Nat}

def within(+x: Nat, +from: Nat, +size: Nat) -> Bool:
  Bool.and(Nat.is_le(from, x), Nat.is_lt(x, Nat.add(from, size)))

def in_band(+band: Nat, +back: Nat) -> Bool:
  Bool.or(Nat.is_eq(band, 0n), Nat.is_lt(back, band))

# Does row `r` of the pass see row `k` of the pass?
def sees_row(look: Look, +r: Nat, +k: Nat) -> Bool:
  match look:
    case See{+row, +rows, +near, _, +band}:
      Bool.and(Bool.and(within(r, row, rows), Bool.and(Nat.is_le(near, k), Nat.is_lt(k, Nat.add(row, rows)))),
        Bool.or(Nat.is_eq(band, 0n), Bool.and(Nat.is_le(k, r), Nat.is_lt(Nat.sub(r, k), band))))

# Does the token `r` places into the look see the prefix token that is `back`
# tokens before the end of the prefix? The last one has back = 1.
def sees_back(look: Look, +r: Nat, +back: Nat) -> Bool:
  match look:
    case See{_, rows, _, far, +band}:
      Bool.and(Bool.and(Nat.is_lt(r, rows), Nat.is_le(back, far)), in_band(band, Nat.add(r, back)))

# The prefix, for full attention: one look, in both directions.
def whole(+prefix: Nat) -> List<&2, Look>:
  See{0n, prefix, 0n, 0n, 0n} <> Nil{}

# The prefix, for sliding attention: pieces of at most 1 + spare rows, each
# with the `reach` tokens before it. The window is 1 + reach.
def pieces(fuel: Nat, +left: Nat, +row: Nat, +spare: Nat, +reach: Nat) -> List<&2, Look>:
  match fuel left:
    case 0n _:
      Nil{}
    case 1n+more 0n:
      Nil{}
    case 1n+more 1n+rest:
      See{row, 1n+Nat.min(spare, rest), Nat.sub(row, reach), 0n, 1n+reach}
        <> pieces(more, Nat.sub(rest, spare), Nat.add(row, 1n+Nat.min(spare, rest)), spare, reach)

# The questions. Each sees `far` tokens of the prefix, and itself.
def questions(lens: List<&2, Nat>, +row: Nat, +far: Nat, +band: Nat) -> List<&2, Look>:
  match lens:
    case Nil{}:
      Nil{}
    case +len <> rest:
      See{row, len, row, far, band} <> questions(rest, Nat.add(row, len), far, band)

def places(lens: List<&2, Nat>, +row: Nat, +place: Nat) -> List<&2, Turn>:
  match lens:
    case Nil{}:
      Nil{}
    case +len <> rest:
      Put{row, len, place} <> places(rest, Nat.add(row, len), place)

# The answer to a question is read at its last token.
def reads(lens: List<&2, Nat>, +row: Nat) -> List<&2, Nat>:
  match lens:
    case Nil{}:
      Nil{}
    case +len <> rest:
      Nat.sub(Nat.add(row, len), 1n) <> reads(rest, Nat.add(row, len))

def total(lens: List<&2, Nat>) -> Nat:
  match lens:
    case Nil{}:
      0n
    case len <> rest:
      Nat.add(len, total(rest))

# ---------------------------------------------------------------------------
# The layers. The last one computes only the rows that are read.
# ---------------------------------------------------------------------------
type Layer is Data:
  Full{}
  Sliding{}

type Beat is Data:
  Every{layer: Layer}
  Answers{layer: Layer}

def is_end(layers: List<&2, Layer>) -> Bool:
  match layers:
    case Nil{}:
      True{}
    case layer <> rest:
      False{}

def beat(end: Bool, layer: Layer) -> Beat:
  match end:
    case True{}:
      Answers{layer}
    case False{}:
      Every{layer}

def walk(layers: List<&2, Layer>) -> List<&2, Beat>:
  match layers:
    case Nil{}:
      Nil{}
    case layer <> +rest:
      beat(is_end(rest), layer) <> walk(rest)

# ---------------------------------------------------------------------------
# Remembered states, the latest first. `size` is what one costs in memory.
# ---------------------------------------------------------------------------
type Room is Data:
  Own{key: Nat, size: Nat}

def is_room(+key: Nat, room: Room) -> Bool:
  match room:
    case Own{k, _}:
      Nat.is_eq(key, k)

def recalls(+key: Nat, rooms: List<&2, Room>) -> Bool:
  match rooms:
    case Nil{}:
      False{}
    case room <> rest:
      Bool.or(is_room(key, room), recalls(key, rest))

def put_unless(same: Bool, room: Room, rest: List<&2, Room>) -> List<&2, Room>:
  match same:
    case True{}:
      rest
    case False{}:
      room <> rest

def without(+key: Nat, rooms: List<&2, Room>) -> List<&2, Room>:
  match rooms:
    case Nil{}:
      Nil{}
    case +room <> rest:
      put_unless(is_room(key, room), room, without(key, rest))

def held(rooms: List<&2, Room>) -> Nat:
  match rooms:
    case Nil{}:
      0n
    case Own{_, size} <> rest:
      Nat.add(size, held(rest))

def keep_if(fits: Bool, room: Room, rest: List<&2, Room>) -> List<&2, Room>:
  match fits:
    case True{}:
      room <> rest
    case False{}:
      Nil{}

# Keep the latest ones that fit together.
def fit(rooms: List<&2, Room>, +budget: Nat) -> List<&2, Room>:
  match rooms:
    case Nil{}:
      Nil{}
    case Own{+key, +size} <> rest:
      keep_if(Nat.is_le(size, budget), Own{key, size}, fit(rest, Nat.sub(budget, size)))

def remember(+key: Nat, size: Nat, rooms: List<&2, Room>, budget: Nat) -> List<&2, Room>:
  fit(Own{key, size} <> without(key, rooms), budget)

# ---------------------------------------------------------------------------
# One request.
# ---------------------------------------------------------------------------
type Reason is Data:
  NoQuestion{}
  EmptyText{}
  TooLong{}

type Pass is Data:
  Do{
    turns: List<&2, Turn>,
    full: List<&2, Look>,
    sliding: List<&2, Look>,
    reads: List<&2, Nat>,
    kept: Nat
  }

type Verdict is Data:
  Refuse{why: Reason}
  Run{pass: Pass}

# The model as the kernel knows it: a window of 1 + reach tokens, pieces of
# 1 + piece rows, and the most tokens that a request may have.
type Body is Data:
  Can{reach: Nat, piece: Nat, most: Nat}

def fresh(+prefix: Nat, +lens: List<&2, Nat>, +reach: Nat, +piece: Nat) -> Pass:
  Do{
    Put{0n, prefix, 0n} <> places(lens, prefix, prefix),
    List.append(&2, Look, whole(prefix), questions(lens, prefix, prefix, 0n)),
    List.append(&2, Look, pieces(prefix, prefix, 0n, piece, reach), questions(lens, prefix, Nat.min(prefix, reach), 1n+reach)),
    reads(lens, prefix),
    Nat.min(prefix, reach)
  }

def again(+prefix: Nat, +lens: List<&2, Nat>, +reach: Nat) -> Pass:
  Do{
    places(lens, 0n, prefix),
    questions(lens, 0n, prefix, 0n),
    questions(lens, 0n, Nat.min(prefix, reach), 1n+reach),
    reads(lens, 0n),
    Nat.min(prefix, reach)
  }

def pass(known: Bool, +prefix: Nat, +lens: List<&2, Nat>, +reach: Nat, +piece: Nat) -> Pass:
  match known:
    case True{}:
      again(prefix, lens, reach)
    case False{}:
      fresh(prefix, lens, reach, piece)

def some_empty(lens: List<&2, Nat>) -> Bool:
  match lens:
    case Nil{}:
      False{}
    case len <> rest:
      Bool.or(Nat.is_eq(len, 0n), some_empty(rest))

def no_question(lens: List<&2, Nat>) -> Bool:
  match lens:
    case Nil{}:
      True{}
    case len <> rest:
      False{}

def judge(none: Bool, empty: Bool, long: Bool, pass: Pass) -> Verdict:
  match none:
    case True{}:
      Refuse{NoQuestion{}}
    case False{}:
      match empty:
        case True{}:
          Refuse{EmptyText{}}
        case False{}:
          match long:
            case True{}:
              Refuse{TooLong{}}
            case False{}:
              Run{pass}

# A request that is too long is refused, never cut.
def decide(body: Body, known: Bool, +prefix: Nat, +lens: List<&2, Nat>) -> Verdict:
  match body:
    case Can{reach, piece, most}:
      judge(no_question(lens),
        Bool.or(Nat.is_eq(prefix, 0n), some_empty(lens)),
        Nat.is_lt(most, Nat.add(prefix, total(lens))),
        pass(known, prefix, lens, reach, piece))

# ---------------------------------------------------------------------------
# The answer. Probabilities are whole millionths.
# ---------------------------------------------------------------------------
def largest(ps: List<&2, Nat>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case +p <> rest:
      Nat.max(p, largest(rest))

def first_of(ps: List<&2, Nat>, +value: Nat) -> Nat:
  match ps:
    case Nil{}:
      0n
    case p <> rest:
      Bool.pick(Nat, Nat.is_eq(p, value), 0n, 1n+first_of(rest, value))

# The option with the largest probability; the first of several.
def choose(+ps: List<&2, Nat>) -> Nat:
  first_of(ps, largest(ps))

def level_sum(ps: List<&2, Nat>, +level: Nat) -> Nat:
  match ps:
    case Nil{}:
      0n
    case p <> rest:
      Nat.add(Nat.mul(level, p), level_sum(rest, 1n+level))

# The expected level, in millionths of a level.
def rate(ps: List<&2, Nat>) -> Nat:
  level_sum(ps, 0n)

def count(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case _ <> rest:
      1n+count(rest)

def apart(+x: Nat, +y: Nat) -> Nat:
  Nat.add(Nat.sub(x, y), Nat.sub(y, x))

# How far the levels are from `mode`, each times its probability.
def spread(ps: List<&2, Nat>, +level: Nat, +mode: Nat) -> Nat:
  match ps:
    case Nil{}:
      0n
    case p <> rest:
      Nat.add(Nat.mul(apart(level, mode), p), spread(rest, 1n+level, mode))

# The same from the middle, in half levels, if all levels were equally likely.
def even_spread(ps: List<&2, Nat>, +twice: Nat, +last: Nat) -> Nat:
  match ps:
    case Nil{}:
      0n
    case p <> rest:
      Nat.add(apart(twice, last), even_spread(rest, 2n+twice, last))

# x out of y, in parts of `one`. Nothing out of nothing is nothing.
def share(+one: Nat, +x: Nat, +y: Nat) -> Nat:
  Nat.min(one, Nat.div(Nat.mul(one, x), y))

# Confidence in a choice: 0 if all options are equally likely, `one` if one is certain.
def sure(+one: Nat, +ps: List<&2, Nat>) -> Nat:
  share(one, Nat.sub(Nat.mul(count(ps), largest(ps)), total(ps)), Nat.mul(Nat.sub(count(ps), 1n), total(ps)))

# Confidence in a level: how close the others are to the likeliest.
def settled(+one: Nat, +ps: List<&2, Nat>) -> Nat:
  Nat.sub(one, share(one, Nat.mul(spread(ps, 0n, choose(ps)), Nat.mul(2n, count(ps))),
    Nat.mul(total(ps), even_spread(ps, 0n, Nat.sub(count(ps), 1n)))))

# ---------------------------------------------------------------------------
# Words for LAWS.bend. Nothing above uses them.
# ---------------------------------------------------------------------------
def alone(looks: List<&2, Look>) -> Bool:
  match looks:
    case Nil{}:
      True{}
    case See{row, _, near, _, _} <> rest:
      Bool.and(Nat.is_eq(near, row), alone(rest))

def moved(looks: List<&2, Look>, +by: Nat) -> List<&2, Look>:
  match looks:
    case Nil{}:
      Nil{}
    case See{row, rows, near, far, band} <> rest:
      See{Nat.add(row, by), rows, Nat.add(near, by), far, band} <> moved(rest, by)

def only_prefix(looks: List<&2, Look>, +end: Nat) -> Bool:
  match looks:
    case Nil{}:
      True{}
    case See{row, rows, _, far, _} <> rest:
      Bool.and(Bool.and(Nat.is_le(Nat.add(row, rows), end), Nat.is_eq(far, 0n)), only_prefix(rest, end))

# Where the looks end, if each starts where the one before it ended.
def looks_to(looks: List<&2, Look>, +at: Nat) -> Nat:
  match looks:
    case Nil{}:
      at
    case See{row, +rows, _, _, _} <> rest:
      Bool.pick(Nat, Nat.is_eq(row, at), looks_to(rest, Nat.add(at, rows)), 0n)

def is_answers(beat: Beat) -> Nat:
  match beat:
    case Every{_}:
      0n
    case Answers{_}:
      1n

def answers_in(beats: List<&2, Beat>) -> Nat:
  match beats:
    case Nil{}:
      0n
    case beat <> rest:
      Nat.add(is_answers(beat), answers_in(rest))

def runs(verdict: Verdict) -> Bool:
  match verdict:
    case Refuse{_}:
      False{}
    case Run{_}:
      True{}

def at(ps: List<&2, Nat>, i: Nat) -> Nat:
  match ps i:
    case Nil{} _:
      0n
    case p <> rest 0n:
      p
    case p <> rest 1n+j:
      at(rest, j)

def none_above(ps: List<&2, Nat>, +top: Nat) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case p <> rest:
      Bool.and(Nat.is_le(p, top), none_above(rest, top))

# Is each reading the last row of its question?
def reads_end(reads: List<&2, Nat>, looks: List<&2, Look>) -> Bool:
  match reads looks:
    case Nil{} Nil{}:
      True{}
    case Nil{} _ <> _:
      False{}
    case _ <> _ Nil{}:
      False{}
    case r <> rs See{row, rows, _, _, _} <> ls:
      Bool.and(Nat.is_eq(1n+r, Nat.add(row, rows)), reads_end(rs, ls))

def full_of(pass: Pass) -> List<&2, Look>:
  match pass:
    case Do{_, full, _, _, _}:
      full

def sliding_of(pass: Pass) -> List<&2, Look>:
  match pass:
    case Do{_, _, sliding, _, _}:
      sliding

# Do all looks have this band?
def banded(looks: List<&2, Look>, +band: Nat) -> Bool:
  match looks:
    case Nil{}:
      True{}
    case See{_, _, _, _, b} <> rest:
      Bool.and(Nat.is_eq(b, band), banded(rest, band))

# Does each look see the `reach` rows before it, as far as there are any?
def reaching(looks: List<&2, Look>, +reach: Nat) -> Bool:
  match looks:
    case Nil{}:
      True{}
    case See{row, _, near, _, _} <> rest:
      Bool.and(Nat.is_eq(near, Nat.sub(row, reach)), reaching(rest, reach))

# Does token r of each look, if it has so many, see the state token `back`?
def all_see_back(looks: List<&2, Look>, +r: Nat, +back: Nat) -> Bool:
  match looks:
    case Nil{}:
      True{}
    case See{+row, +rows, +near, +far, +band} <> rest:
      Bool.and(Bool.or(Nat.is_le(rows, r), sees_back(See{row, rows, near, far, band}, r, back)), all_see_back(rest, r, back))
