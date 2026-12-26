import Base
import ./wproof_bits.bend as X
import ./wproof_div.bend as D
import ./wproof_mul.bend as M
import ./wire.bend as W

def chunk(x: Word(6n), y: Word(26n)) -> U32:
  U32{X.join(6n, 26n, x, y)}

def data6(x: Word(6n)) -> U32:
  chunk(x, Word.zero(26n))

def tag(x: Word(6n)) -> U32:
  chunk(x, WCon{False{}, WCon{True{}, Word.zero(24n)}})

def encode(+x: Word(6n)) -> {U32.add(128, data6(x)) == tag(x) : U32}:
  Equal.cong(Word(32n), U32, w => U32{w},
    Word.add(32n, X.word(128), X.join(6n, 26n, x, Word.zero(26n))),
    X.join(6n, 26n, x, WCon{False{}, WCon{True{}, Word.zero(24n)}}),
    X.add_left(6n, 26n, x, WCon{False{}, WCon{True{}, Word.zero(24n)}}, Word.zero(26n)))

def decode(+x: Word(6n)) -> {U32.sub(tag(x), 128) == data6(x) : U32}:
  Equal.cong(Word(32n), U32, w => U32{w},
    Word.sub(32n, X.join(6n, 26n, x, WCon{False{}, WCon{True{}, Word.zero(24n)}}), X.word(128)),
    X.join(6n, 26n, x, Word.zero(26n)), X.adc_right(6n, 26n, x,
      WCon{False{}, WCon{True{}, Word.zero(24n)}}, WCon{False{}, WCon{True{}, Word.zero(24n)}}, True{}))

def valid(+x: Word(6n)) -> {Bool.and(U32.is_ge(tag(x), 128), U32.is_lt(tag(x), 192)) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_ge(tag(x), 128), True{}, X.ge_of_lt(U32.cmp(tag(x), 128),
    X.lt(6n, 26n, x, WCon{False{}, WCon{True{}, Word.zero(24n)}}, WCon{False{}, WCon{True{}, Word.zero(24n)}}))) :
    {Bool.and(_, U32.is_lt(tag(x), 192)) == True{} : Bool}
  X.lt(6n, 26n, x, WCon{False{}, WCon{True{}, Word.zero(24n)}}, WCon{True{}, WCon{True{}, Word.zero(24n)}})

def add_zero(+n: Nat, +w: Word(n)) -> {Word.add(n, w, Word.zero(n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      %add_zero(p, t) : {WCon{False{}, Word.add(p, t, Word.zero(p))} == WCon{False{}, _} : Word(1n+p)}
      {==}
    case 1n+p WCon{True{}, t}:
      %add_zero(p, t) : {WCon{True{}, Word.add(p, t, Word.zero(p))} == WCon{True{}, _} : Word(1n+p)}
      {==}

def combine(+w: Word(32n), +x: Word(6n)) ->
    {U32.add(U32.mul(U32{w}, 64), data6(x)) == chunk(x, M.low(32n, 26n, w)) : U32}:
  +a = M.low(32n, 26n, w)
  %Equal.sym(U32, U32.mul(U32{w}, 64), chunk(Word.zero(6n), a), M.mul64(w)) :
    {U32.add(_, data6(x)) == chunk(x, a) : U32}
  %add_zero(26n, a) : {U32.add(chunk(Word.zero(6n), a), data6(x)) == chunk(x, _) : U32}
  Equal.cong(Word(32n), U32, z => U32{z},
    Word.add(32n, X.join(6n, 26n, Word.zero(6n), a), X.join(6n, 26n, x, Word.zero(26n))),
    X.join(6n, 26n, x, Word.add(26n, a, Word.zero(26n))), X.add_left(6n, 26n, x, a, Word.zero(26n)))

def follow(+n: Nat, +q: U32, +x: Word(6n), +minimum: U32, +text: String) ->
    {W.byte(W.Reading{1n+n, q, minimum, text}, U32.add(128, data6(x))) ==
      W.follow(True{}, n, U32.add(U32.mul(q, 64), data6(x)), minimum, text) : W.Text}:
  %Equal.sym(U32, U32.add(128, data6(x)), tag(x), encode(x)) :
    {W.byte(W.Reading{1n+n, q, minimum, text}, _) == W.follow(True{}, n, U32.add(U32.mul(q, 64), data6(x)), minimum, text) : W.Text}
  %valid(x) : {W.byte(W.Reading{1n+n, q, minimum, text}, tag(x)) == W.follow(_, n, U32.add(U32.mul(q, 64), data6(x)), minimum, text) : W.Text}
  %decode(x) : {W.byte(W.Reading{1n+n, q, minimum, text}, tag(x)) ==
    W.follow(Bool.and(U32.is_ge(tag(x), 128), U32.is_lt(tag(x), 192)), n, U32.add(U32.mul(q, 64), _), minimum, text) : W.Text}
  {==}

def low6(+w: Word(32n)) -> Word(6n):
  WCon{X.bit(32n, w, 0n), WCon{X.bit(32n, w, 1n), WCon{X.bit(32n, w, 2n), WCon{X.bit(32n, w, 3n), WCon{X.bit(32n, w, 4n), WCon{X.bit(32n, w, 5n), WNil{}}}}}}}

def split(+w: Word(32n)) -> {chunk(low6(w), M.low(32n, 26n, X.quotient(32n, w, 5n))) == U32{w} : U32}:
  match w:
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# Continuation bytes recover exactly one base-64 digit, for any prefix.
def resume(+c: U32, +n: Nat, +minimum: U32, +text: String) ->
    {W.byte(W.Reading{1n+n, U32.div(c, 64), minimum, text}, U32.add(128, U32.mod(c, 64))) == W.follow(True{}, n, c, minimum, text) : W.Text}:
  match c:
    case U32{w}:
      +q = X.quotient(32n, w, 5n)
      +x = low6(w)
      %Equal.sym(U32, U32.div(U32{w}, 64), U32{q}, D.div6(w)) :
        {W.byte(W.Reading{1n+n, _, minimum, text}, U32.add(128, U32.mod(U32{w}, 64))) == W.follow(True{}, n, U32{w}, minimum, text) : W.Text}
      %Equal.sym(U32, U32.mod(U32{w}, 64), data6(x), D.mod6(w)) :
        {W.byte(W.Reading{1n+n, U32{q}, minimum, text}, U32.add(128, _)) == W.follow(True{}, n, U32{w}, minimum, text) : W.Text}
      %split(w) : {W.byte(W.Reading{1n+n, U32{q}, minimum, text}, U32.add(128, data6(x))) == W.follow(True{}, n, _, minimum, text) : W.Text}
      %combine(q, x) : {W.byte(W.Reading{1n+n, U32{q}, minimum, text}, U32.add(128, data6(x))) == W.follow(True{}, n, _, minimum, text) : W.Text}
      follow(n, U32{q}, x, minimum, text)

def compose6(+w: Word(32n)) ->
    {X.quotient(32n, w, 11n) == X.quotient(32n, X.quotient(32n, w, 5n), 5n) : Word(32n)}:
  match w:
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def div12(+c: U32) -> {U32.div(c, 4096) == U32.div(U32.div(c, 64), 64) : U32}:
  match c:
    case U32{w}:
      %Equal.sym(U32, U32.div(U32{w}, 64), U32{X.quotient(32n, w, 5n)}, D.div6(w)) :
        {U32.div(U32{w}, 4096) == U32.div(_, 64) : U32}
      %Equal.sym(U32, U32.div(U32{X.quotient(32n, w, 5n)}, 64), U32{X.quotient(32n, X.quotient(32n, w, 5n), 5n)}, D.div6(X.quotient(32n, w, 5n))) :
        {U32.div(U32{w}, 4096) == _ : U32}
      %compose6(w) : {U32.div(U32{w}, 4096) == U32{_} : U32}
      D.div12(w)

def compose12(+w: Word(32n)) ->
    {X.quotient(32n, w, 17n) == X.quotient(32n, X.quotient(32n, w, 11n), 5n) : Word(32n)}:
  match w:
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def div18(+c: U32) -> {U32.div(c, 262144) == U32.div(U32.div(c, 4096), 64) : U32}:
  match c:
    case U32{w}:
      %Equal.sym(U32, U32.div(U32{w}, 4096), U32{X.quotient(32n, w, 11n)}, D.div12(w)) :
        {U32.div(U32{w}, 262144) == U32.div(_, 64) : U32}
      %Equal.sym(U32, U32.div(U32{X.quotient(32n, w, 11n)}, 64), U32{X.quotient(32n, X.quotient(32n, w, 11n), 5n)}, D.div6(X.quotient(32n, w, 11n))) :
        {U32.div(U32{w}, 262144) == _ : U32}
      %compose12(w) : {U32.div(U32{w}, 262144) == U32{_} : U32}
      D.div18(w)
