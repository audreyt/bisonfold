import Base
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B

# Low bits come first. At an aligned boundary the lower bits cannot
# borrow, carry, or change the outcome of a strict comparison.
def join(n: Nat, -m: Nat, x: Word(n), y: Word(m)) -> Word(Nat.add(n, m)):
  match n x:
    case 0n WNil{}:
      y
    case 1n+p WCon{h, t}:
      WCon{h, join(p, m, t, y)}

def adc_right(+n: Nat, +m: Nat, x: Word(n), -a: Word(m), -b: Word(m), +f: Bool) ->
    {Word.adc(Nat.add(n, m), join(n, m, x, a), join(n, m, Word.zero(n), b), f, f) ==
      join(n, m, x, Word.adc(m, a, b, f, f)) : Word(Nat.add(n, m))}:
  match n x f:
    case 0n WNil{} _:
      {==}
    case 1n+p WCon{False{}, t} False{}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), z => WCon{False{}, z},
        Word.add(Nat.add(p, m), join(p, m, t, a), join(p, m, Word.zero(p), b)),
        join(p, m, t, Word.add(m, a, b)), adc_right(p, m, t, a, b, False{}))
    case 1n+p WCon{True{}, t} False{}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), z => WCon{True{}, z},
        Word.add(Nat.add(p, m), join(p, m, t, a), join(p, m, Word.zero(p), b)),
        join(p, m, t, Word.add(m, a, b)), adc_right(p, m, t, a, b, False{}))
    case 1n+p WCon{False{}, t} True{}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), z => WCon{False{}, z},
        Word.sub(Nat.add(p, m), join(p, m, t, a), join(p, m, Word.zero(p), b)),
        join(p, m, t, Word.sub(m, a, b)), adc_right(p, m, t, a, b, True{}))
    case 1n+p WCon{True{}, t} True{}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), z => WCon{True{}, z},
        Word.sub(Nat.add(p, m), join(p, m, t, a), join(p, m, Word.zero(p), b)),
        join(p, m, t, Word.sub(m, a, b)), adc_right(p, m, t, a, b, True{}))

def add_left(+n: Nat, +m: Nat, x: Word(n), -a: Word(m), -b: Word(m)) ->
    {Word.add(Nat.add(n, m), join(n, m, Word.zero(n), a), join(n, m, x, b)) ==
      join(n, m, x, Word.add(m, a, b)) : Word(Nat.add(n, m))}:
  match n x:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), z => WCon{False{}, z},
        Word.add(Nat.add(p, m), join(p, m, Word.zero(p), a), join(p, m, t, b)),
        join(p, m, t, Word.add(m, a, b)), add_left(p, m, t, a, b))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), z => WCon{True{}, z},
        Word.add(Nat.add(p, m), join(p, m, Word.zero(p), a), join(p, m, t, b)),
        join(p, m, t, Word.add(m, a, b)), add_left(p, m, t, a, b))

def cmp_low(c: Cmp, h: Bool) ->
    {Cmp.is_lt(Word.cmp.fin(h, False{}, c)) == Cmp.is_lt(c) : Bool}:
  match c h:
    case LT{} _:
      {==}
    case GT{} _:
      {==}
    case EQ{} True{}:
      {==}
    case EQ{} False{}:
      {==}

def lt(+n: Nat, +m: Nat, x: Word(n), +a: Word(m), +b: Word(m)) ->
    {Cmp.is_lt(Word.cmp(Nat.add(n, m), join(n, m, x, a), join(n, m, Word.zero(n), b))) ==
      Cmp.is_lt(Word.cmp(m, a, b)) : Bool}:
  match n x:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{h, +t}:
      %lt(p, m, t, a, b) : {Cmp.is_lt(Word.cmp.fin(h, False{}, Word.cmp(Nat.add(p, m),
        join(p, m, t, a), join(p, m, Word.zero(p), b)))) == _ : Bool}
      cmp_low(Word.cmp(Nat.add(p, m), join(p, m, t, a), join(p, m, Word.zero(p), b)), h)

def ge_of_lt(c: Cmp, h: {Cmp.is_lt(c) == False{} : Bool}) -> {Cmp.is_ge(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, B.true_ne_false()(h))
    case EQ{}:
      {==}
    case GT{}:
      {==}

def ge_bit(c: Cmp, b: Bool, h: {Cmp.is_lt(c) == Bool.not(b) : Bool}) -> {Cmp.is_ge(c) == b : Bool}:
  match c b:
    case LT{} True{}:
      Equal.sym(Bool, True{}, False{}, h)
    case LT{} False{}:
      {==}
    case EQ{} True{}:
      {==}
    case EQ{} False{}:
      Equal.sym(Bool, False{}, True{}, h)
    case GT{} True{}:
      {==}
    case GT{} False{}:
      Equal.sym(Bool, False{}, True{}, h)

def word(c: U32) -> Word(32n):
  match c:
    case U32{w}:
      w

def bit(m: Nat, w: Word(m), i: Nat) -> Bool:
  match m w i:
    case 0n WNil{} _:
      False{}
    case 1n+p WCon{h, _} 0n:
      h
    case 1n+p WCon{_, t} 1n+j:
      bit(p, t, j)

# The quotient bit for divisor 2^(i+1) is bit i of the preceding prefix.
def quotient(+m: Nat, w: Word(m), +i: Nat) -> Word(m):
  match m w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{_, +t}:
      WCon{bit(p, t, i), quotient(p, t, i)}
