# Local proofs for operations whose mathlib modules depend on nat.bend's
# div_mod_eq (written for the pre-2.0.41 projections of Nat.divmod).
import Base
import 0x922883dfb92864314351fac0bbd64a8f/equal.bend as E
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B

def add_zero(+x: Nat) -> {Nat.add(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      E.cong_succ(Nat.add(p, 0n), p, add_zero(p))

def add_next(+x: Nat, -n: Nat) -> {Nat.add(x, 1n+n) == 1n+Nat.add(x, n) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      E.cong_succ(Nat.add(p, 1n+n), 1n+Nat.add(p, n), add_next(p, n))

def pred(x: Nat) -> Nat:
  match x:
    case 0n:
      0n
    case 1n+p:
      p

def cancel(-a: Nat, -b: Nat, e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, pred, 1n+a, 1n+b, e)

def zero_ne_next(-p: Nat, e: {0n == 1n+p : Nat}) -> Empty:
  %e : Bool.pick(Type, Nat.is_eq(_, 0n), Unit, Empty)
  Unit{}

def word_same(+n: Nat, +bits: Word(n)) -> {Word.cmp(n, bits, bits) == EQ{} : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match bits:
        case WCon{b, rest}:
          %Equal.sym(Cmp, Word.cmp(p, rest, rest), EQ{}, word_same(p, rest)) : {Word.cmp.fin(b, b, _) == EQ{} : Cmp}
          B.cmp_refl(b)

def string_same(+s: String) -> {String.eq(s, s) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{U32{bits}}, rest}:
      %Equal.sym(Cmp, Word.cmp(32n, bits, bits), EQ{}, word_same(32n, bits)) : {String.eq.go(rest, rest, Cmp.is_eq(_)) == True{} : Bool}
      string_same(rest)
