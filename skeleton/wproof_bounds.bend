import Base
import ./wproof_bits.bend as X
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B

# A comparison cannot discard a strict inequality in the upper bits.
def le_tail(c: Cmp, -x: Bool, -y: Bool, h: {Cmp.is_le(Word.cmp.fin(x, y, c)) == True{} : Bool}) ->
    {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      h

def le_of_lt(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      h

def not_below_zero(+m: Nat, +a: Word(m), h: {Cmp.is_lt(Word.cmp(m, a, Word.zero(m))) == True{} : Bool}) -> Empty:
  match m a:
    case 0n WNil{}:
      B.false_ne_true()(h)
    case 1n+p WCon{i, t}:
      not_below_zero(p, t, Equal.trans(Bool, Cmp.is_lt(Word.cmp(p, t, Word.zero(p))),
        Cmp.is_lt(Word.cmp.fin(i, False{}, Word.cmp(p, t, Word.zero(p)))), True{},
        Equal.sym(Bool, Cmp.is_lt(Word.cmp.fin(i, False{}, Word.cmp(p, t, Word.zero(p)))),
          Cmp.is_lt(Word.cmp(p, t, Word.zero(p))), X.cmp_low(Word.cmp(p, t, Word.zero(p)), i)), h))

def lt_tail(c: Cmp, h: {Cmp.is_lt(Word.cmp.fin(True{}, True{}, c)) == True{} : Bool}) ->
    {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      h
    case GT{}:
      h

def lt_forced(c: Cmp, h: {Cmp.is_le(Word.cmp.fin(True{}, False{}, c)) == True{} : Bool}) ->
    {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      h
    case GT{}:
      h

def zero(+m: Nat, +a: Word(m), h: {Cmp.is_le(Word.cmp(m, a, Word.zero(m))) == True{} : Bool}) ->
    {a == Word.zero(m) : Word(m)}:
  match m a:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      %zero(p, t, le_tail(Word.cmp(p, t, Word.zero(p)), False{}, False{}, h)) :
        {WCon{False{}, t} == WCon{False{}, _} : Word(1n+p)}
      {==}
    case 1n+p WCon{True{}, t}:
      Empty.absurd({WCon{True{}, t} == Word.zero(1n+p) : Word(1n+p)},
        not_below_zero(p, t, lt_forced(Word.cmp(p, t, Word.zero(p)), h)))

def upper(+n: Nat, +m: Nat, +x: Word(n), +y: Word(n), +a: Word(m),
    h: {Cmp.is_le(Word.cmp(Nat.add(n, m), X.join(n, m, x, a), X.join(n, m, y, Word.zero(m)))) == True{} : Bool}) ->
    {a == Word.zero(m) : Word(m)}:
  match n x y:
    case 0n WNil{} WNil{}:
      zero(m, a, h)
    case 1n+p WCon{i, u} WCon{j, v}:
      upper(p, m, u, v, a, le_tail(Word.cmp(Nat.add(p, m), X.join(p, m, u, a), X.join(p, m, v, Word.zero(m))), i, j, h))

def below_one(+m: Nat, +a: Word(1n+m),
    h: {Cmp.is_lt(Word.cmp(1n+m, a, WCon{True{}, Word.zero(m)})) == True{} : Bool}) ->
    {a == Word.zero(1n+m) : Word(1n+m)}:
  match a:
    case WCon{False{}, t}:
      %zero(m, t, le_tail(Word.cmp(m, t, Word.zero(m)), False{}, True{},
        le_of_lt(Word.cmp.fin(False{}, True{}, Word.cmp(m, t, Word.zero(m))), h))) :
        {WCon{False{}, t} == WCon{False{}, _} : Word(1n+m)}
      {==}
    case WCon{True{}, t}:
      Empty.absurd({WCon{True{}, t} == Word.zero(1n+m) : Word(1n+m)}, not_below_zero(m, t,
        lt_tail(Word.cmp(m, t, Word.zero(m)), h)))

# Compare the aligned high part, dropping all unconstrained low bits.
def aligned(+n: Nat, +m: Nat, +x: Word(n), +a: Word(m), +b: Word(m), -ok: Bool,
    h: {Cmp.is_lt(Word.cmp(Nat.add(n, m), X.join(n, m, x, a), X.join(n, m, Word.zero(n), b))) == ok : Bool}) ->
    {Cmp.is_lt(Word.cmp(m, a, b)) == ok : Bool}:
  %X.lt(n, m, x, a, b) : {_ == ok : Bool}
  h

def cap(+n: Nat, +m: Nat, +x: Word(n), +a: Word(1n+m),
    h: {Cmp.is_lt(Word.cmp(Nat.add(n, 1n+m), X.join(n, 1n+m, x, a),
      X.join(n, 1n+m, Word.zero(n), WCon{True{}, Word.zero(m)}))) == True{} : Bool}) ->
    {a == Word.zero(1n+m) : Word(1n+m)}:
  below_one(m, a, aligned(n, 1n+m, x, a, WCon{True{}, Word.zero(m)}, True{}, h))
