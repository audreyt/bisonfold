import Base
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B
import 0x922883dfb92864314351fac0bbd64a8f/equal.bend as E

# The pinned mathlib's nat module (also imported by list and u32) uses
# Pair.fst/snd for Nat.div/mod, unlike Bend 2.0.41. Prove the needed facts
# about Base comparisons directly, without importing that module.
def impossible(-T: Type, h: {False{} == True{} : Bool}) -> T:
  Empty.absurd(T, B.false_ne_true()(h))

def or_left(a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      impossible({b == True{} : Bool}, h)

def or_right(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or_cases(a: Bool, -b: Bool, -T: Type, h: {Bool.or(a, b) == True{} : Bool},
    left: {a == True{} : Bool} -> T, right: {b == True{} : Bool} -> T) -> T:
  match a:
    case True{}:
      left({==})
    case False{}:
      right(h)

def eq_refl(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      eq_refl(p)

def nat_eq(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      impossible({0n == 1n+q : Nat}, h)
    case 1n+p 0n:
      impossible({1n+p == 0n : Nat}, h)
    case 1n+p 1n+q:
      E.cong_succ(p, q, nat_eq(p, q, h))

def add_succ(a: Nat, -b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      E.cong_succ(Nat.add(p, 1n+b), 1n+Nat.add(p, b), add_succ(p, b))

def le_refl(n: Nat) -> {Nat.is_le(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      le_refl(p)

def le_zero_left(n: Nat) -> {Nat.is_le(0n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def le_min(n: Nat, +a: Nat, b: Nat, h: {Nat.is_le(n, Nat.min(a, b)) == True{} : Bool}) -> {Bool.and(Nat.is_le(n, a), Nat.is_le(n, b)) == True{} : Bool}:
  match n a b:
    case 0n _ _:
      B.and_eq_true(Nat.is_le(0n, a), Nat.is_le(0n, b), le_zero_left(a), le_zero_left(b))
    case 1n+p 0n _:
      h
    case 1n+p 1n+x 0n:
      impossible({Bool.and(Nat.is_le(p, x), False{}) == True{} : Bool}, h)
    case 1n+p 1n+x 1n+y:
      le_min(p, x, y, h)

def le_max_left(a: Nat, b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n _:
      le_zero_left(b)
    case 1n+p 0n:
      le_refl(p)
    case 1n+p 1n+q:
      le_max_left(p, q)

def le_max_right(n: Nat, a: Nat, b: Nat, h: {Nat.is_le(n, b) == True{} : Bool}) -> {Nat.is_le(n, Nat.max(a, b)) == True{} : Bool}:
  match n a b:
    case 0n _ _:
      le_zero_left(Nat.max(a, b))
    case 1n+p 0n _:
      h
    case 1n+p 1n+x 0n:
      impossible({Nat.is_le(p, x) == True{} : Bool}, h)
    case 1n+p 1n+x 1n+y:
      le_max_right(p, x, y, h)

def lt_not_eq(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      impossible({True{} == False{} : Bool}, h)
    case GT{}:
      {==}

def lt_next(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      impossible({Nat.is_lt(p, 0n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      lt_next(p, q, h)

def lt_succ(n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      lt_succ(p)

# Word.cmp compares tails first. An EQ result requires both tails and
# the current bits to agree.
def cmp_bit(t: Cmp, a: Bool, b: Bool, h: {Cmp.is_eq(Word.cmp.fin(a, b, t)) == True{} : Bool}) -> {a == b : Bool}:
  match t:
    case EQ{}:
      B.eq_of_cmp_eq(a, b, h)
    case LT{}:
      impossible({a == b : Bool}, h)
    case GT{}:
      impossible({a == b : Bool}, h)

def cmp_tail(t: Cmp, -a: Bool, -b: Bool, h: {Cmp.is_eq(Word.cmp.fin(a, b, t)) == True{} : Bool}) -> {Cmp.is_eq(t) == True{} : Bool}:
  match t:
    case EQ{}:
      {==}
    case LT{}:
      h
    case GT{}:
      h

def word_eq(n: Nat, a: Word(n), b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n++p:
      match a b:
        case WCon{+x, +xs} WCon{+y, +ys}:
          +t = Word.cmp(p, xs, ys)
          E.cong2(Bool, Word(p), Word(1n+p), u => us => WCon{u, us},
            x, y, xs, ys, cmp_bit(t, x, y, h), word_eq(p, xs, ys, cmp_tail(t, x, y, h)))

def word_refl(n: Nat, a: Word(n)) -> {Word.cmp(n, a, a) == EQ{} : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      match a:
        case WCon{+x, +xs}:
          %Equal.sym(Cmp, Word.cmp(p, xs, xs), EQ{}, word_refl(p, xs)) : {Word.cmp.fin(x, x, _) == EQ{} : Cmp}
          B.cmp_refl(x)

def token_eq(a: U32, b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{x} U32{y}:
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, word_eq(32n, x, y, h))

def token_refl(a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{x}:
      Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, x, x), EQ{}, word_refl(32n, x))
