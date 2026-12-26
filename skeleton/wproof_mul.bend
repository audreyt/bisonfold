import Base
import ./wproof_bits.bend as X

# A multiplier with low bit zero preserves the accumulator's low bit.
# Dropping that bit commutes with every step of shift-and-add.
def shift(n: Nat, b: Word(n)) ->
    {Word.shl(1n+n, WCon{False{}, b}) == WCon{False{}, Word.shl(n, b)} : Word(1n+n)}:
  match n b:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{_, _}:
      {==}

def peel(+m: Nat, +n: Nat, +w: Word(m), +b: Word(n), +a: Word(n), +x: Bool) ->
    {Word.mul.go(1n+n, m, w, WCon{False{}, b}, WCon{x, a}) ==
      WCon{x, Word.mul.go(n, m, w, b, a)} : Word(1n+n)}:
  match m w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      %Equal.sym(Word(1n+n), Word.shl(1n+n, WCon{False{}, b}), WCon{False{}, Word.shl(n, b)}, shift(n, b)) :
        {Word.mul.go(1n+n, p, t, _, WCon{x, a}) == WCon{x, Word.mul.go(n, p, t, Word.shl(n, b), a)} : Word(1n+n)}
      peel(p, n, t, Word.shl(n, b), a, x)
    case 1n+p WCon{True{}, t}:
      %Equal.sym(Word(1n+n), Word.shl(1n+n, WCon{False{}, b}), WCon{False{}, Word.shl(n, b)}, shift(n, b)) :
        {Word.mul.go(1n+n, p, t, _, Word.add(1n+n, WCon{x, a}, WCon{False{}, b})) ==
          WCon{x, Word.mul.go(n, p, t, Word.shl(n, b), Word.add(n, a, b))} : Word(1n+n)}
      %Equal.sym(Word(1n+n), Word.add(1n+n, WCon{x, a}, WCon{False{}, b}), WCon{x, Word.add(n, a, b)},
        X.adc_right(1n, n, WCon{x, WNil{}}, a, b, False{})) :
        {Word.mul.go(1n+n, p, t, WCon{False{}, Word.shl(n, b)}, _) ==
          WCon{x, Word.mul.go(n, p, t, Word.shl(n, b), Word.add(n, a, b))} : Word(1n+n)}
      peel(p, n, t, Word.shl(n, b), Word.add(n, a, b), x)

def one(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, Word.zero(p)}

def bump_zero(n: Nat) -> {Word.shl.put(n, False{}, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %bump_zero(p) : {Word.shl.put(1n+p, False{}, Word.zero(1n+p)) == WCon{False{}, _} : Word(1n+p)}
      {==}

def bump(n: Nat) -> {Word.shl(1n+n, one(1n+n)) == WCon{False{}, one(n)} : Word(1n+n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %bump_zero(p) : {WCon{False{}, WCon{True{}, Word.shl.put(p, False{}, Word.zero(p))}} ==
        WCon{False{}, WCon{True{}, _}} : Word(2n+p)}
      {==}

def low(m: Nat, +n: Nat, w: Word(m)) -> Word(n):
  match m n w:
    case 0n _ WNil{}:
      Word.zero(n)
    case 1n+p 0n _:
      WNil{}
    case 1n+p 1n+q WCon{h, t}:
      WCon{h, low(p, q, t)}

def zero_width(m: Nat, w: Word(m)) ->
    {Word.mul.go(0n, m, w, WNil{}, WNil{}) == WNil{} : Word(0n)}:
  match m w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      zero_width(p, t)
    case 1n+p WCon{True{}, t}:
      zero_width(p, t)

def zero_add(+n: Nat) -> {Word.add(n, Word.zero(n), Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %zero_add(p) : {Word.add(1n+p, Word.zero(1n+p), Word.zero(1n+p)) == WCon{False{}, _} : Word(1n+p)}
      {==}

def unit_step(+m: Nat, +n: Nat, +w: Word(m), +x: Bool, ih: {Word.mul.go(n, m, w, one(n), Word.zero(n)) == low(m, n, w) : Word(n)}) ->
    {Word.mul.go(1n+n, m, w, Word.shl(1n+n, one(1n+n)), WCon{x, Word.zero(n)}) ==
      WCon{x, low(m, n, w)} : Word(1n+n)}:
  %ih : {Word.mul.go(1n+n, m, w, Word.shl(1n+n, one(1n+n)), WCon{x, Word.zero(n)}) == WCon{x, _} : Word(1n+n)}
  %Equal.sym(Word(1n+n), Word.shl(1n+n, one(1n+n)), WCon{False{}, one(n)}, bump(n)) :
    {Word.mul.go(1n+n, m, w, _, WCon{x, Word.zero(n)}) == WCon{x, Word.mul.go(n, m, w, one(n), Word.zero(n))} : Word(1n+n)}
  peel(m, n, w, one(n), Word.zero(n), x)

def unit(+m: Nat, +n: Nat, +w: Word(m)) ->
    {Word.mul.go(n, m, w, one(n), Word.zero(n)) == low(m, n, w) : Word(n)}:
  match m n w:
    case 0n _ WNil{}:
      {==}
    case 1n+p 0n _:
      zero_width(1n+p, w)
    case 1n+p 1n+q WCon{False{}, t}:
      unit_step(p, q, t, False{}, unit(p, q, t))
    case 1n+p 1n+q WCon{True{}, t}:
      %Equal.sym(Word(q), Word.add(q, Word.zero(q), Word.zero(q)), Word.zero(q), zero_add(q)) :
        {Word.mul.go(1n+q, p, t, Word.shl(1n+q, one(1n+q)), WCon{True{}, _}) ==
          WCon{True{}, low(p, q, t)} : Word(1n+q)}
      unit_step(p, q, t, True{}, unit(p, q, t))

def mul64(+w: Word(32n)) -> {U32.mul(U32{w}, 64) == U32{X.join(6n, 26n, Word.zero(6n), low(32n, 26n, w))} : U32}:
  %unit(32n, 26n, w) : {U32.mul(U32{w}, 64) == U32{X.join(6n, 26n, Word.zero(6n), _)} : U32}
  %peel(32n, 26n, w, one(26n), Word.zero(26n), False{}) :
    {U32.mul(U32{w}, 64) == U32{X.join(5n, 27n, Word.zero(5n), _)} : U32}
  %peel(32n, 27n, w, X.join(1n, 26n, Word.zero(1n), one(26n)), Word.zero(27n), False{}) :
    {U32.mul(U32{w}, 64) == U32{X.join(4n, 28n, Word.zero(4n), _)} : U32}
  %peel(32n, 28n, w, X.join(2n, 26n, Word.zero(2n), one(26n)), Word.zero(28n), False{}) :
    {U32.mul(U32{w}, 64) == U32{X.join(3n, 29n, Word.zero(3n), _)} : U32}
  %peel(32n, 29n, w, X.join(3n, 26n, Word.zero(3n), one(26n)), Word.zero(29n), False{}) :
    {U32.mul(U32{w}, 64) == U32{X.join(2n, 30n, Word.zero(2n), _)} : U32}
  %peel(32n, 30n, w, X.join(4n, 26n, Word.zero(4n), one(26n)), Word.zero(30n), False{}) :
    {U32.mul(U32{w}, 64) == U32{X.join(1n, 31n, Word.zero(1n), _)} : U32}
  %peel(32n, 31n, w, X.join(5n, 26n, Word.zero(5n), one(26n)), Word.zero(31n), False{}) :
    {U32.mul(U32{w}, 64) == U32{X.join(0n, 32n, Word.zero(0n), _)} : U32}
  {==}
