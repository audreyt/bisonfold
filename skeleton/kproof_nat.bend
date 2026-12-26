import Base
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B
import 0x922883dfb92864314351fac0bbd64a8f/equal.bend as E

# Arithmetic used by the kernel proofs. The nat module of bend-mathlib
# 0.8.2.0 uses different projections for divmod than Base in Bend 2.0.41.

def same(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      same(p)

def add_zero(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      E.cong_succ(Nat.add(p, 0n), p, add_zero(p))

def add_next(n: Nat, -m: Nat) -> {1n+Nat.add(n, m) == Nat.add(n, 1n+m) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      E.cong_succ(1n+Nat.add(p, m), Nat.add(p, 1n+m), add_next(p, m))

def commute(n: Nat, +m: Nat) -> {Nat.add(n, m) == Nat.add(m, n) : Nat}:
  match n:
    case 0n:
      Equal.sym(Nat, Nat.add(m, 0n), m, add_zero(m))
    case 1n+p:
      %add_next(m, p) : {1n+Nat.add(p, m) == _ : Nat}
      E.cong_succ(Nat.add(p, m), Nat.add(m, p), commute(p, m))

# Moving the row origin and stepping past a question commute.
def shift(row: Nat, len: Nat, by: Nat) -> {Nat.add(Nat.add(row, len), by) == Nat.add(Nat.add(row, by), len) : Nat}:
  match row:
    case 0n:
      commute(len, by)
    case 1n+p:
      E.cong_succ(Nat.add(Nat.add(p, len), by), Nat.add(Nat.add(p, by), len), shift(p, len, by))

def le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def zero_le(n: Nat) -> le(0n, n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

# Charge the head first, then spend at most the balance on the tail.
def charge(cost: Nat, budget: Nat, -tail: Nat, fits: le(cost, budget), rest: le(tail, Nat.sub(budget, cost)))
    -> le(Nat.add(cost, tail), budget):
  match cost budget:
    case 0n 0n:
      rest
    case 0n 1n+b:
      rest
    case 1n+c 0n:
      fits
    case 1n+c 1n+b:
      charge(c, b, tail, fits, rest)

def refl(n: Nat) -> le(n, n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      refl(p)

def raise_bound(n: Nat, m: Nat, h: le(n, m)) -> le(n, 1n+m):
  match n m:
    case 0n _:
      {==}
    case 1n+p 0n:
      Empty.absurd(le(p, 0n), B.false_ne_true(h))
    case 1n+p 1n+q:
      raise_bound(p, q, h)

def sub_bound(+n: Nat, +m: Nat) -> le(Nat.sub(n, m), n):
  match n m:
    case 0n _:
      {==}
    case 1n+p 0n:
      refl(1n+p)
    case 1n+p 1n+q:
      raise_bound(Nat.sub(p, q), p, sub_bound(p, q))

def min_bound(a: Nat, b: Nat) -> le(Nat.min(a, b), a):
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      min_bound(p, q)

def max_bound(a: Nat, b: Nat) -> le(a, Nat.max(a, b)):
  match a b:
    case 0n _:
      zero_le(b)
    case 1n+p 0n:
      refl(1n+p)
    case 1n+p 1n+q:
      max_bound(p, q)

def widen(n: Nat, low: Nat, p: Nat, h: le(n, low)) -> le(n, Nat.max(p, low)):
  match n low p:
    case 0n _ _:
      zero_le(Nat.max(p, low))
    case 1n+i 0n _:
      Empty.absurd(le(1n+i, Nat.max(p, 0n)), B.false_ne_true(h))
    case 1n+i 1n+j 0n:
      h
    case 1n+i 1n+j 1n+k:
      widen(i, j, k, h)

def equal(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({0n == 1n+q : Nat}, B.false_ne_true(h))
    case 1n+p 0n:
      Empty.absurd({1n+p == 0n : Nat}, B.false_ne_true(h))
    case 1n+p 1n+q:
      E.cong_succ(p, q, equal(p, q, h))

# If a was not a hit, all occurrences of the maximum must be on the right.
def max_miss(+a: Nat, +b: Nat, miss: {Nat.is_eq(a, Nat.max(a, b)) == False{} : Bool})
    -> {b == Nat.max(a, b) : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      hit = Equal.sym(Bool, Nat.is_eq(p, p), True{}, same(p))
      Empty.absurd({0n == 1n+p : Nat},
        B.true_ne_false(Equal.trans(Bool, True{}, Nat.is_eq(p, p), False{}, hit, miss)))
    case 1n+p 1n+q:
      E.cong_succ(q, Nat.max(p, q), max_miss(p, q, miss))

# A window of width 1 + reach includes distance reach itself.
def inclusive(n: Nat, m: Nat, h: {Nat.is_lt(n, 1n+m) == True{} : Bool}) -> le(n, m):
  match n m:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n 0n:
      h
    case 2n+p 0n:
      h
    case 1n+p 1n+q:
      inclusive(p, q, h)

def drop_offset(+r: Nat, +back: Nat, +reach: Nat, h: le(Nat.add(r, back), reach)) -> le(back, reach):
  match r reach:
    case 0n _:
      h
    case 1n+p 0n:
      Empty.absurd(le(back, 0n), B.false_ne_true(h))
    case 1n+p 1n+q:
      raise_bound(back, q, drop_offset(p, back, q, h))

def both_bounds(n: Nat, a: Nat, b: Nat, ha: le(n, a), hb: le(n, b)) -> le(n, Nat.min(a, b)):
  match n a b:
    case 0n _ _:
      zero_le(Nat.min(a, b))
    case 1n+p 0n _:
      ha
    case 1n+p 1n+i 0n:
      hb
    case 1n+p 1n+i 1n+j:
      both_bounds(p, i, j, ha, hb)

# The row either lies beyond this question or has a visibility proof.
def at_row(len: Nat, r: Nat, -seen: Bool, show: {Nat.is_lt(r, len) == True{} : Bool} -> {seen == True{} : Bool})
    -> {Bool.or(Nat.is_le(len, r), seen) == True{} : Bool}:
  match len r:
    case 0n 0n:
      {==}
    case 0n 1n+j:
      {==}
    case 1n+i 0n:
      show({==})
    case 1n+i 1n+j:
      at_row(i, j, seen, show)

# Removing a piece preserves the end of the prefix, even if the last
# piece is shorter than the available space.
def split(rest: Nat, spare: Nat) -> {Nat.add(Nat.min(spare, rest), Nat.sub(rest, spare)) == rest : Nat}:
  match rest spare:
    case 0n 0n:
      {==}
    case 0n 1n+s:
      {==}
    case 1n+r 0n:
      {==}
    case 1n+r 1n+s:
      E.cong_succ(Nat.add(Nat.min(s, r), Nat.sub(r, s)), r, split(r, s))

def piece_end(row: Nat, rest: Nat, spare: Nat)
    -> {Nat.add(Nat.add(row, 1n+Nat.min(spare, rest)), Nat.sub(rest, spare)) == Nat.add(row, 1n+rest) : Nat}:
  match row:
    case 0n:
      E.cong_succ(Nat.add(Nat.min(spare, rest), Nat.sub(rest, spare)), rest, split(rest, spare))
    case 1n+p:
      E.cong_succ(Nat.add(Nat.add(p, 1n+Nat.min(spare, rest)), Nat.sub(rest, spare)),
        Nat.add(p, 1n+rest), piece_end(p, rest, spare))

def start_le_end(start: Nat, len: Nat) -> le(start, Nat.add(start, len)):
  match start:
    case 0n:
      zero_le(len)
    case 1n+p:
      start_le_end(p, len)

def trans(a: Nat, b: Nat, c: Nat, ab: le(a, b), bc: le(b, c)) -> le(a, c):
  match a b c:
    case 0n _ _:
      zero_le(c)
    case 1n+i 0n _:
      Empty.absurd(le(1n+i, c), B.false_ne_true(ab))
    case 1n+i 1n+j 0n:
      bc
    case 1n+i 1n+j 1n+k:
      trans(i, j, k, ab, bc)
