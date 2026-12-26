import Base
import ./wproof_bits.bend as X

# Divisor 64: move the top of the 6-bit window into the quotient.
def rem6(+m: Nat, +w: Word(m)) -> U32:
  U32{WCon{X.bit(m, w, 0n), WCon{X.bit(m, w, 1n), WCon{X.bit(m, w, 2n), WCon{X.bit(m, w, 3n), WCon{X.bit(m, w, 4n), WCon{X.bit(m, w, 5n), Word.zero(26n)}}}}}}}

def step6(-p: Nat, -q: Word(p), +x: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool) ->
    {U32.divmod.go.rec(p, x, 64, (q, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(26n)}}}}}}})) ==
      (WCon{b5, q}, U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, Word.zero(26n)}}}}}}}) : Word(1n+p) & U32}:
  match b5:
    case False{}:
      %Equal.sym(Bool, U32.is_ge(U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, Word.zero(26n)}}}}}}}, 64), False{},
        X.ge_bit(U32.cmp(U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, Word.zero(26n)}}}}}}}, 64), False{}, X.lt(6n, 26n, WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WNil{}}}}}}}, Word.zero(26n), WCon{True{}, Word.zero(25n)}))) :
        {U32.divmod.go.fin(p, q, U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, Word.zero(26n)}}}}}}}, 64, _) == (WCon{False{}, q}, U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, Word.zero(26n)}}}}}}}) : Word(1n+p) & U32}
      {==}
    case True{}:
      %Equal.sym(Bool, U32.is_ge(U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{True{}, Word.zero(25n)}}}}}}}}, 64), True{},
        X.ge_bit(U32.cmp(U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{True{}, Word.zero(25n)}}}}}}}}, 64), True{}, X.lt(6n, 26n, WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WNil{}}}}}}}, WCon{True{}, Word.zero(25n)}, WCon{True{}, Word.zero(25n)}))) :
        {U32.divmod.go.fin(p, q, U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{True{}, Word.zero(25n)}}}}}}}}, 64, _) == (WCon{True{}, q}, U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, Word.zero(26n)}}}}}}}) : Word(1n+p) & U32}
      %X.adc_right(6n, 26n, WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WNil{}}}}}}}, WCon{True{}, Word.zero(25n)}, WCon{True{}, Word.zero(25n)}, True{}) :
        {(WCon{True{}, q}, U32.sub(U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{True{}, Word.zero(25n)}}}}}}}}, 64)) == (WCon{True{}, q}, U32{_}) : Word(1n+p) & U32}
      {==}

def dm6(+m: Nat, +w: Word(m)) ->
    {U32.divmod.go(m, w, 64) == (X.quotient(m, w, 5n), rem6(m, w)) : Word(m) & U32}:
  match m w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{x, t}:
      %Equal.sym(Word(p) & U32, U32.divmod.go(p, t, 64), (X.quotient(p, t, 5n), rem6(p, t)), dm6(p, t)) :
        {U32.divmod.go.rec(p, x, 64, _) == (X.quotient(1n+p, WCon{x, t}, 5n), rem6(1n+p, WCon{x, t})) : Word(1n+p) & U32}
      step6(p, X.quotient(p, t, 5n), x, X.bit(p, t, 0n), X.bit(p, t, 1n), X.bit(p, t, 2n), X.bit(p, t, 3n), X.bit(p, t, 4n), X.bit(p, t, 5n))

def div6(+w: Word(32n)) -> {U32.div(U32{w}, 64) == U32{X.quotient(32n, w, 5n)} : U32}:
  Equal.cong(Word(32n) & U32, U32, qr => U32.div.fin(qr), U32.divmod.go(32n, w, 64),
    (X.quotient(32n, w, 5n), rem6(32n, w)), dm6(32n, w))

# Divisor 4096: move the top of the 12-bit window into the quotient.
def rem12(+m: Nat, +w: Word(m)) -> U32:
  U32{WCon{X.bit(m, w, 0n), WCon{X.bit(m, w, 1n), WCon{X.bit(m, w, 2n), WCon{X.bit(m, w, 3n), WCon{X.bit(m, w, 4n), WCon{X.bit(m, w, 5n), WCon{X.bit(m, w, 6n), WCon{X.bit(m, w, 7n), WCon{X.bit(m, w, 8n), WCon{X.bit(m, w, 9n), WCon{X.bit(m, w, 10n), WCon{X.bit(m, w, 11n), Word.zero(20n)}}}}}}}}}}}}}

def step12(-p: Nat, -q: Word(p), +x: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool, +b8: Bool, +b9: Bool, +b10: Bool, +b11: Bool) ->
    {U32.divmod.go.rec(p, x, 4096, (q, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, Word.zero(20n)}}}}}}}}}}}}})) ==
      (WCon{b11, q}, U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, Word.zero(20n)}}}}}}}}}}}}}) : Word(1n+p) & U32}:
  match b11:
    case False{}:
      %Equal.sym(Bool, U32.is_ge(U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, Word.zero(20n)}}}}}}}}}}}}}, 4096), False{},
        X.ge_bit(U32.cmp(U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, Word.zero(20n)}}}}}}}}}}}}}, 4096), False{}, X.lt(12n, 20n, WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WNil{}}}}}}}}}}}}}, Word.zero(20n), WCon{True{}, Word.zero(19n)}))) :
        {U32.divmod.go.fin(p, q, U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, Word.zero(20n)}}}}}}}}}}}}}, 4096, _) == (WCon{False{}, q}, U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, Word.zero(20n)}}}}}}}}}}}}}) : Word(1n+p) & U32}
      {==}
    case True{}:
      %Equal.sym(Bool, U32.is_ge(U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{True{}, Word.zero(19n)}}}}}}}}}}}}}}, 4096), True{},
        X.ge_bit(U32.cmp(U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{True{}, Word.zero(19n)}}}}}}}}}}}}}}, 4096), True{}, X.lt(12n, 20n, WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WNil{}}}}}}}}}}}}}, WCon{True{}, Word.zero(19n)}, WCon{True{}, Word.zero(19n)}))) :
        {U32.divmod.go.fin(p, q, U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{True{}, Word.zero(19n)}}}}}}}}}}}}}}, 4096, _) == (WCon{True{}, q}, U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, Word.zero(20n)}}}}}}}}}}}}}) : Word(1n+p) & U32}
      %X.adc_right(12n, 20n, WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WNil{}}}}}}}}}}}}}, WCon{True{}, Word.zero(19n)}, WCon{True{}, Word.zero(19n)}, True{}) :
        {(WCon{True{}, q}, U32.sub(U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{True{}, Word.zero(19n)}}}}}}}}}}}}}}, 4096)) == (WCon{True{}, q}, U32{_}) : Word(1n+p) & U32}
      {==}

def dm12(+m: Nat, +w: Word(m)) ->
    {U32.divmod.go(m, w, 4096) == (X.quotient(m, w, 11n), rem12(m, w)) : Word(m) & U32}:
  match m w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{x, t}:
      %Equal.sym(Word(p) & U32, U32.divmod.go(p, t, 4096), (X.quotient(p, t, 11n), rem12(p, t)), dm12(p, t)) :
        {U32.divmod.go.rec(p, x, 4096, _) == (X.quotient(1n+p, WCon{x, t}, 11n), rem12(1n+p, WCon{x, t})) : Word(1n+p) & U32}
      step12(p, X.quotient(p, t, 11n), x, X.bit(p, t, 0n), X.bit(p, t, 1n), X.bit(p, t, 2n), X.bit(p, t, 3n), X.bit(p, t, 4n), X.bit(p, t, 5n), X.bit(p, t, 6n), X.bit(p, t, 7n), X.bit(p, t, 8n), X.bit(p, t, 9n), X.bit(p, t, 10n), X.bit(p, t, 11n))

def div12(+w: Word(32n)) -> {U32.div(U32{w}, 4096) == U32{X.quotient(32n, w, 11n)} : U32}:
  Equal.cong(Word(32n) & U32, U32, qr => U32.div.fin(qr), U32.divmod.go(32n, w, 4096),
    (X.quotient(32n, w, 11n), rem12(32n, w)), dm12(32n, w))

# Divisor 262144: move the top of the 18-bit window into the quotient.
def rem18(+m: Nat, +w: Word(m)) -> U32:
  U32{WCon{X.bit(m, w, 0n), WCon{X.bit(m, w, 1n), WCon{X.bit(m, w, 2n), WCon{X.bit(m, w, 3n), WCon{X.bit(m, w, 4n), WCon{X.bit(m, w, 5n), WCon{X.bit(m, w, 6n), WCon{X.bit(m, w, 7n), WCon{X.bit(m, w, 8n), WCon{X.bit(m, w, 9n), WCon{X.bit(m, w, 10n), WCon{X.bit(m, w, 11n), WCon{X.bit(m, w, 12n), WCon{X.bit(m, w, 13n), WCon{X.bit(m, w, 14n), WCon{X.bit(m, w, 15n), WCon{X.bit(m, w, 16n), WCon{X.bit(m, w, 17n), Word.zero(14n)}}}}}}}}}}}}}}}}}}}

def step18(-p: Nat, -q: Word(p), +x: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool, +b8: Bool, +b9: Bool, +b10: Bool, +b11: Bool, +b12: Bool, +b13: Bool, +b14: Bool, +b15: Bool, +b16: Bool, +b17: Bool) ->
    {U32.divmod.go.rec(p, x, 262144, (q, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, Word.zero(14n)}}}}}}}}}}}}}}}}}}})) ==
      (WCon{b17, q}, U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, Word.zero(14n)}}}}}}}}}}}}}}}}}}}) : Word(1n+p) & U32}:
  match b17:
    case False{}:
      %Equal.sym(Bool, U32.is_ge(U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, Word.zero(14n)}}}}}}}}}}}}}}}}}}}, 262144), False{},
        X.ge_bit(U32.cmp(U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, Word.zero(14n)}}}}}}}}}}}}}}}}}}}, 262144), False{}, X.lt(18n, 14n, WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WNil{}}}}}}}}}}}}}}}}}}}, Word.zero(14n), WCon{True{}, Word.zero(13n)}))) :
        {U32.divmod.go.fin(p, q, U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, Word.zero(14n)}}}}}}}}}}}}}}}}}}}, 262144, _) == (WCon{False{}, q}, U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, Word.zero(14n)}}}}}}}}}}}}}}}}}}}) : Word(1n+p) & U32}
      {==}
    case True{}:
      %Equal.sym(Bool, U32.is_ge(U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{True{}, Word.zero(13n)}}}}}}}}}}}}}}}}}}}}, 262144), True{},
        X.ge_bit(U32.cmp(U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{True{}, Word.zero(13n)}}}}}}}}}}}}}}}}}}}}, 262144), True{}, X.lt(18n, 14n, WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WNil{}}}}}}}}}}}}}}}}}}}, WCon{True{}, Word.zero(13n)}, WCon{True{}, Word.zero(13n)}))) :
        {U32.divmod.go.fin(p, q, U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{True{}, Word.zero(13n)}}}}}}}}}}}}}}}}}}}}, 262144, _) == (WCon{True{}, q}, U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, Word.zero(14n)}}}}}}}}}}}}}}}}}}}) : Word(1n+p) & U32}
      %X.adc_right(18n, 14n, WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WNil{}}}}}}}}}}}}}}}}}}}, WCon{True{}, Word.zero(13n)}, WCon{True{}, Word.zero(13n)}, True{}) :
        {(WCon{True{}, q}, U32.sub(U32{WCon{x, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{True{}, Word.zero(13n)}}}}}}}}}}}}}}}}}}}}, 262144)) == (WCon{True{}, q}, U32{_}) : Word(1n+p) & U32}
      {==}

def dm18(+m: Nat, +w: Word(m)) ->
    {U32.divmod.go(m, w, 262144) == (X.quotient(m, w, 17n), rem18(m, w)) : Word(m) & U32}:
  match m w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{x, t}:
      %Equal.sym(Word(p) & U32, U32.divmod.go(p, t, 262144), (X.quotient(p, t, 17n), rem18(p, t)), dm18(p, t)) :
        {U32.divmod.go.rec(p, x, 262144, _) == (X.quotient(1n+p, WCon{x, t}, 17n), rem18(1n+p, WCon{x, t})) : Word(1n+p) & U32}
      step18(p, X.quotient(p, t, 17n), x, X.bit(p, t, 0n), X.bit(p, t, 1n), X.bit(p, t, 2n), X.bit(p, t, 3n), X.bit(p, t, 4n), X.bit(p, t, 5n), X.bit(p, t, 6n), X.bit(p, t, 7n), X.bit(p, t, 8n), X.bit(p, t, 9n), X.bit(p, t, 10n), X.bit(p, t, 11n), X.bit(p, t, 12n), X.bit(p, t, 13n), X.bit(p, t, 14n), X.bit(p, t, 15n), X.bit(p, t, 16n), X.bit(p, t, 17n))

def div18(+w: Word(32n)) -> {U32.div(U32{w}, 262144) == U32{X.quotient(32n, w, 17n)} : U32}:
  Equal.cong(Word(32n) & U32, U32, qr => U32.div.fin(qr), U32.divmod.go(32n, w, 262144),
    (X.quotient(32n, w, 17n), rem18(32n, w)), dm18(32n, w))

def mod6(+w: Word(32n)) -> {U32.mod(U32{w}, 64) == rem6(32n, w) : U32}:
  Equal.cong(Word(32n) & U32, U32, qr => U32.mod.fin(qr), U32.divmod.go(32n, w, 64),
    (X.quotient(32n, w, 5n), rem6(32n, w)), dm6(32n, w))
