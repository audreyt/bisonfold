import Base
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B

# Word.cmp consults the low bits only after the remaining words compare EQ.
def tail_eq(order: Cmp, -a: Bool, -b: Bool, h: {Cmp.is_eq(Word.cmp.fin(a, b, order)) == True{} : Bool}) ->
    {Cmp.is_eq(order) == True{} : Bool}:
  match order:
    case EQ{}:
      {==}
    case LT{}:
      h
    case GT{}:
      h

def bit_eq(order: Cmp, a: Bool, b: Bool, h: {Cmp.is_eq(Word.cmp.fin(a, b, order)) == True{} : Bool}) ->
    {a == b : Bool}:
  match order:
    case EQ{}:
      B.eq_of_cmp_eq(a, b, h)
    case LT{}:
      Empty.absurd({a == b : Bool}, B.false_ne_true()(h))
    case GT{}:
      Empty.absurd({a == b : Bool}, B.false_ne_true()(h))

def word_eq(+n: Nat, +x: Word(n), +y: Word(n), +h: {Cmp.is_eq(Word.cmp(n, x, y)) == True{} : Bool}) ->
    {x == y : Word(n)}:
  match n x y:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+p WCon{a, xs} WCon{b, ys}:
      +order = Word.cmp(p, xs, ys)
      %bit_eq(order, a, b, h) : {WCon{a, xs} == WCon{_, ys} : Word(1n+p)}
      %word_eq(p, xs, ys, tail_eq(order, a, b, h)) : {WCon{a, xs} == WCon{a, _} : Word(1n+p)}
      {==}

def eq(x: U32, y: U32, h: {U32.is_eq(x, y) == True{} : Bool}) -> {x == y : U32}:
  match x y:
    case U32{a} U32{b}:
      Equal.cong(Word(32n), U32, w => U32{w}, a, b, word_eq(32n, a, b, h))

# If 2*x + bit < 2*y, the low bit cannot be the reason: x < y.
def drop_bit(order: Cmp, bit: Bool, h: {Cmp.is_lt(Word.cmp.fin(bit, False{}, order)) == True{} : Bool}) ->
    {Cmp.is_lt(order) == True{} : Bool}:
  match order bit:
    case LT{} _:
      {==}
    case EQ{} False{}:
      h
    case EQ{} True{}:
      h
    case GT{} _:
      h

def not_negative(+n: Nat, +x: Word(n), h: {Cmp.is_lt(Word.cmp(n, x, Word.zero(n))) == True{} : Bool}) -> Empty:
  match n x:
    case 0n WNil{}:
      B.false_ne_true()(h)
    case 1n+p WCon{bit, xs}:
      not_negative(p, xs, drop_bit(Word.cmp(p, xs, Word.zero(p)), bit, h))

def below_one_bits(order: Cmp, bit: Bool, nonneg: {Cmp.is_lt(order) == True{} : Bool} -> Empty,
    h: {Cmp.is_lt(Word.cmp.fin(bit, True{}, order)) == True{} : Bool}) ->
    {Cmp.is_eq(Word.cmp.fin(bit, False{}, order)) == True{} : Bool}:
  match order bit:
    case LT{} _:
      Empty.absurd({False{} == True{} : Bool}, nonneg({==}))
    case EQ{} False{}:
      {==}
    case EQ{} True{}:
      h
    case GT{} _:
      h

def below_one(+p: Nat, +x: Word(1n+p),
    h: {Cmp.is_lt(Word.cmp(1n+p, x, WCon{True{}, Word.zero(p)})) == True{} : Bool}) ->
    {Word.zero(1n+p) == x : Word(1n+p)}:
  match x:
    case WCon{bit, xs}:
      same = below_one_bits(Word.cmp(p, xs, Word.zero(p)), bit, not_negative(p, xs), h)
      Equal.sym(Word(1n+p), WCon{bit, xs}, Word.zero(1n+p), word_eq(1n+p, WCon{bit, xs}, Word.zero(1n+p), same))

def four(a: Bool, b: Bool, c: Bool, d: Bool, hi: Word(28n)) -> U32:
  U32{WCon{a, WCon{b, WCon{c, WCon{d, hi}}}}}

def drop_four(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +hi: Word(28n), +bound: Word(28n),
    h: {U32.is_lt(four(a, b, c, d, hi), four(False{}, False{}, False{}, False{}, bound)) == True{} : Bool}) ->
    {Cmp.is_lt(Word.cmp(28n, hi, bound)) == True{} : Bool}:
  +t = Word.cmp(28n, hi, bound)
  +u = Word.cmp.fin(d, False{}, t)
  +v = Word.cmp.fin(c, False{}, u)
  drop_bit(t, d, drop_bit(u, c, drop_bit(v, b, drop_bit(Word.cmp.fin(b, False{}, v), a, h))))

# The two bounds leave exactly four or five low bits unconstrained.
def below16(-P: U32 -> Type, +x: U32, small: {U32.is_lt(x, 16) == True{} : Bool},
    cases: @a:Bool -> @b:Bool -> @c:Bool -> @d:Bool -> P(four(a, b, c, d, Word.zero(28n)))) -> P(x):
  match x:
    case U32{WCon{a, WCon{b, WCon{c, WCon{d, hi}}}}}:
      less = drop_four(a, b, c, d, hi, WCon{True{}, Word.zero(27n)}, small)
      %below_one(27n, hi, less) : P(four(a, b, c, d, _))
      cases(a, b, c, d)

def below32(-P: U32 -> Type, +x: U32, small: {U32.is_lt(x, 32) == True{} : Bool},
    cases: @a:Bool -> @b:Bool -> @c:Bool -> @d:Bool -> @e:Bool -> P(four(a, b, c, d, WCon{e, Word.zero(27n)}))) -> P(x):
  match x:
    case U32{WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, hi}}}}}}:
      +one = {WCon{True{}, Word.zero(26n)} : Word(27n)}
      less = drop_four(a, b, c, d, WCon{e, hi}, WCon{False{}, one}, small)
      %below_one(26n, hi, drop_bit(Word.cmp(27n, hi, one), e, less)) : P(four(a, b, c, d, WCon{e, _}))
      cases(a, b, c, d, e)
