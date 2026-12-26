import Base
import ./backend.bend as D
import ./backend_laws.bend as L
import ./wproof_bits.bend as W
import ./wproof_mul.bend as M
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B

def L.payload_length(xs):
  match xs:
    case Nil{}:
      {==}
    case x <> more:
      Equal.cong(Nat, Nat, n => 4n+n, List.length(&2, U32, D.pack(more)),
        Nat.mul(List.length(&2, U32, more), 4n), L.payload_length(more))

def L.payload_order(xs, ys):
  match xs:
    case Nil{}:
      {==}
    case x <> more:
      Equal.cong(D.Row(), D.Row(), r => D.put(x, r), D.pack(List.append(&2, U32, more, ys)),
        List.append(&2, U32, D.pack(more), D.pack(ys)), L.payload_order(more, ys))

def add_zero(+n: Nat, +w: Word(n)) -> {Word.add(n, Word.zero(n), w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      %add_zero(p, t) : {Word.add(1n+p, Word.zero(1n+p), w) == WCon{False{}, _} : Word(1n+p)}
      {==}
    case 1n+p WCon{True{}, t}:
      %add_zero(p, t) : {Word.add(1n+p, Word.zero(1n+p), w) == WCon{True{}, _} : Word(1n+p)}
      {==}

def byte(b: Word(8n)) -> U32:
  U32{W.join(8n, 24n, b, Word.zero(24n))}

def cons(a: Word(8n), t: Word(24n)) -> U32:
  U32{W.join(8n, 24n, a, t)}

def shifted(+t: Word(32n)) ->
  {U32.mul(256, U32{t}) == cons(Word.zero(8n), M.low(32n, 24n, t)) : U32}:
  match t:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_,
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_,
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_,
         WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      Equal.cong(Word(32n), U32, w => U32{w},
        Word.add(32n, Word.zero(32n), W.join(8n, 24n, Word.zero(8n), M.low(32n, 24n, t))),
        W.join(8n, 24n, Word.zero(8n), M.low(32n, 24n, t)),
        add_zero(32n, W.join(8n, 24n, Word.zero(8n), M.low(32n, 24n, t))))

def join_byte(+a: Word(8n), +t: Word(32n)) ->
  {U32.add(byte(a), U32.mul(256, U32{t})) == cons(a, M.low(32n, 24n, t)) : U32}:
  +hi = M.low(32n, 24n, t)
  %Equal.sym(U32, U32.mul(256, U32{t}), cons(Word.zero(8n), hi), shifted(t)) :
    {U32.add(byte(a), _) == cons(a, hi) : U32}
  %add_zero(24n, hi) : {U32.add(byte(a), cons(Word.zero(8n), hi)) == cons(a, _) : U32}
  Equal.cong(Word(32n), U32, w => U32{w},
    Word.add(32n, W.join(8n, 24n, a, Word.zero(24n)), W.join(8n, 24n, Word.zero(8n), hi)),
    W.join(8n, 24n, a, Word.add(24n, Word.zero(24n), hi)), W.adc_right(8n, 24n, a, Word.zero(24n), hi, False{}))

def ones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, ones(p)}

def zero_mask(+n: Nat, +w: Word(n)) ->
  {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{b, t}:
      %B.and_false(b) : {Word.and(1n+p, w, Word.zero(1n+p)) == WCon{_, Word.zero(p)} : Word(1n+p)}
      %zero_mask(p, t) : {Word.and(1n+p, w, Word.zero(1n+p)) == WCon{Bool.and(b, False{}), _} : Word(1n+p)}
      {==}

def mask(+n: Nat, +a: Word(n), +hi: Word(24n)) ->
  {Word.and(Nat.add(n, 24n), W.join(n, 24n, a, hi), W.join(n, 24n, ones(n), Word.zero(24n))) ==
   W.join(n, 24n, a, Word.zero(24n)) : Word(Nat.add(n, 24n))}:
  match n a:
    case 0n WNil{}:
      zero_mask(24n, hi)
    case 1n+p WCon{b, t}:
      -lhs = Word.and(Nat.add(1n+p, 24n), W.join(1n+p, 24n, a, hi), W.join(1n+p, 24n, ones(1n+p), Word.zero(24n)))
      %B.and_true(b) : {lhs == WCon{_, W.join(p, 24n, t, Word.zero(24n))} : Word(1n+Nat.add(p, 24n))}
      %mask(p, t, hi) : {lhs == WCon{Bool.and(b, True{}), _} : Word(1n+Nat.add(p, 24n))}
      {==}

def extract(+a: Word(8n), +hi: Word(24n)) -> {U32.and(cons(a, hi), 255) == byte(a) : U32}:
  Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, W.join(8n, 24n, a, hi), W.join(8n, 24n, ones(8n), Word.zero(24n))),
    W.join(8n, 24n, a, Word.zero(24n)), mask(8n, a, hi))

def extend(+x: U32, +a: Word(8n), +y: U32, +t: Word(32n), low: {x == byte(a) : U32}, high: {y == U32{t} : U32}) ->
  {U32.add(x, U32.mul(256, y)) == cons(a, M.low(32n, 24n, t)) : U32}:
  %Equal.sym(U32, x, byte(a), low) : {U32.add(_, U32.mul(256, y)) == cons(a, M.low(32n, 24n, t)) : U32}
  %Equal.sym(U32, y, U32{t}, high) : {U32.add(byte(a), U32.mul(256, _)) == cons(a, M.low(32n, 24n, t)) : U32}
  join_byte(a, t)

def octet(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool, g: Bool, h: Bool) -> Word(8n):
  WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, WNil{}}}}}}}}}

def triple(a: Word(8n), b: Word(8n), c: Word(8n)) -> Word(24n):
  W.join(8n, 16n, a, W.join(8n, 8n, b, c))

def quad(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> Word(32n):
  W.join(8n, 24n, a, triple(b, c, d))

# Expose the shape of a word, not the values of its bits. All 2^32 choices
# of the bits are covered by this single constructor case.
def recover(+x: U32) ->
  {D.word(U32.and(x, 255), U32.and(U32.shrn(x, 8n), 255), U32.and(U32.shrn(x, 16n), 255), U32.shrn(x, 24n)) == x : U32}:
  match x:
    case U32{WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7,
             WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7,
             WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WCon{c5, WCon{c6, WCon{c7,
             WCon{d0, WCon{d1, WCon{d2, WCon{d3, WCon{d4, WCon{d5, WCon{d6, WCon{d7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +a = octet(a0, a1, a2, a3, a4, a5, a6, a7)
      +b = octet(b0, b1, b2, b3, b4, b5, b6, b7)
      +c = octet(c0, c1, c2, c3, c4, c5, c6, c7)
      +d = octet(d0, d1, d2, d3, d4, d5, d6, d7)
      +z = Word.zero(8n)
      +last = U32.shrn(x, 24n)
      +third = U32.and(U32.shrn(x, 16n), 255)
      +second = U32.and(U32.shrn(x, 8n), 255)
      +cd = U32.add(third, U32.mul(256, last))
      extend(U32.and(x, 255), a, U32.add(second, U32.mul(256, cd)), quad(b, c, d, z), extract(a, triple(b, c, d)),
        extend(second, b, cd, quad(c, d, z, z), extract(b, triple(c, d, z)),
          extend(third, c, last, quad(d, z, z, z), extract(c, triple(d, z, z)), {==})))

def L.word_round_trip(x, rest):
  %recover(x) : {L.decode(D.put(x, rest)) == _ <> L.decode(rest) : D.Row()}
  {==}

def L.payload_round_trip(xs):
  match xs:
    case Nil{}:
      {==}
    case x <> rest:
      %L.payload_round_trip(rest) : {L.decode(D.pack(xs)) == x <> _ : D.Row()}
      L.word_round_trip(x, D.pack(rest))

# The actual unpacker checks the count, accumulating in reverse order.
def unpack(+xs: D.Row(), +acc: D.Row()) ->
  {D.unpack(D.pack(xs), List.length(&2, U32, xs), acc) ==
   IO.pure(D.Reply(), Done{List.reverse.go(&2, U32, acc, xs)}) : IO(D.Reply())}:
  match xs:
    case Nil{}:
      {==}
    case x <> rest:
      %recover(x) :
        {D.unpack(D.pack(xs), List.length(&2, U32, xs), acc) ==
         IO.pure(D.Reply(), Done{List.reverse.go(&2, U32, acc, _ <> rest)}) : IO(D.Reply())}
      unpack(rest, D.word(U32.and(x, 255), U32.and(U32.shrn(x, 8n), 255),
        U32.and(U32.shrn(x, 16n), 255), U32.shrn(x, 24n)) <> acc)

def L.worker_payload_is_unpacked(xs):
  unpack(xs, Nil{})
