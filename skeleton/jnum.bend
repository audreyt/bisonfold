import Base
import ./json_laws.bend as L
import ./json.bend as J
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B
import 0x922883dfb92864314351fac0bbd64a8f/equal.bend as E

# Every transition from NoNum returns NoNum, regardless of the four tests.
def stays(digit: Bool, dot: Bool, exp: Bool, sign: Bool) ->
    {Bool.pick(J.Num, digit, J.NoNum{},
      Bool.pick(J.Num, dot, J.NoNum{},
        Bool.pick(J.Num, exp, J.NoNum{},
          Bool.pick(J.Num, sign, J.NoNum{}, J.NoNum{})))) == J.NoNum{} : J.Num}:
  match digit dot exp sign:
    case True{} _ _ _:
      {==}
    case False{} True{} _ _:
      {==}
    case False{} False{} True{} _:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

def decimal(+c: U32) -> Bool:
  Bool.and(U32.is_ge(c, 48), U32.is_le(c, 57))

def no_step(+c: U32) -> {J.num_step(J.NoNum{}, c) == J.NoNum{} : J.Num}:
  stays(decimal(c), U32.is_eq(c, 46), Bool.or(U32.is_eq(c, 101), U32.is_eq(c, 69)),
    Bool.or(U32.is_eq(c, 43), U32.is_eq(c, 45)))

def L.no_number_stays_none(text):
  match text:
    case SNil{}:
      {==}
    case SCon{Chr{c}, tail}:
      %Equal.sym(J.Num, J.num_step(J.NoNum{}, c), J.NoNum{}, no_step(c)) : {J.is_number(tail, _) == False{} : Bool}
      L.no_number_stays_none(tail)

# A word comparison can report EQ only if both the bit and the tail agree.
def split_eq(-P: Type, x: Bool, y: Bool, order: Cmp, same: {Cmp.is_eq(Word.cmp.fin(x, y, order)) == True{} : Bool},
    join: {x == y : Bool} -> {Cmp.is_eq(order) == True{} : Bool} -> P) -> P:
  match order:
    case EQ{}:
      join(B.eq_of_cmp_eq(x, y, same), {==})
    case LT{}:
      Empty.absurd(P, B.false_ne_true()(same))
    case GT{}:
      Empty.absurd(P, B.false_ne_true()(same))

def word_eq(n: Nat, x: Word(n), y: Word(n), same: {Cmp.is_eq(Word.cmp(n, x, y)) == True{} : Bool}) ->
    {x == y : Word(n)}:
  match n:
    case 0n:
      match x y:
        case WNil{} WNil{}:
          {==}
    case 1n+ +p:
      match x y:
        case WCon{+a, +xs} WCon{+b, +ys}:
          split_eq({WCon{a, xs} == WCon{b, ys} : Word(1n+p)}, a, b, Word.cmp(p, xs, ys), same,
            head => tail => E.cong2(Bool, Word(p), Word(1n+p), bit => rest => WCon{bit, rest},
              a, b, xs, ys, head, word_eq(p, xs, ys, tail)))

def code_eq(x: U32, y: U32, same: {U32.is_eq(x, y) == True{} : Bool}) -> {x == y : U32}:
  match x y:
    case U32{a} U32{b}:
      Equal.cong(Word(32n), U32, w => U32{w}, a, b, word_eq(32n, a, b, same))

def plain(c: U32) -> Type:
  {L.is_plain(J.sort(c)) == True{} : Bool}

def literal(+c: U32, +k: U32, ok: plain(k), same: {U32.is_eq(c, k) == True{} : Bool}) -> plain(c):
  %Equal.sym(U32, c, k, code_eq(c, k, same)) : plain(_)
  ok

# 0x30 and 0x39 have the same upper 28 bits. If those differ, no choice
# of the last four bits can make both bounds hold.
def digit_prefix() -> Word(28n):
  WCon{True{}, WCon{True{}, Word.zero(26n)}}

def with_bits(t: Word(28n), d: Bool, c: Bool, b: Bool, a: Bool) -> U32:
  U32{WCon{a, WCon{b, WCon{c, WCon{d, t}}}}}

def in_range(+order: Cmp, +d: Bool, +c: Bool, +b: Bool, +a: Bool) -> Bool:
  Bool.and(
    Cmp.is_ge(Word.cmp.fin(a, False{}, Word.cmp.fin(b, False{}, Word.cmp.fin(c, False{}, Word.cmp.fin(d, False{}, order))))),
    Cmp.is_le(Word.cmp.fin(a, True{}, Word.cmp.fin(b, False{}, Word.cmp.fin(c, False{}, Word.cmp.fin(d, True{}, order))))))

def prefix_eq(order: Cmp, -d: Bool, -c: Bool, -b: Bool, -a: Bool,
    ok: {in_range(order, d, c, b, a) == True{} : Bool}) -> {Cmp.is_eq(order) == True{} : Bool}:
  match order:
    case EQ{}:
      {==}
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, B.false_ne_true()(ok))
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, B.false_ne_true()(ok))

# Only the low nibble remains: 0..7 and 8..9 are plain; 10..15 exceed 57.
def digit_low(d: Bool, c: Bool, b: Bool, a: Bool,
    ok: {decimal(with_bits(digit_prefix(), d, c, b, a)) == True{} : Bool}) ->
    plain(with_bits(digit_prefix(), d, c, b, a)):
  match d c b:
    case False{} _ _:
      {==}
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      Empty.absurd(plain(with_bits(digit_prefix(), True{}, False{}, True{}, a)), B.false_ne_true()(ok))
    case True{} True{} _:
      Empty.absurd(plain(with_bits(digit_prefix(), True{}, True{}, b, a)), B.false_ne_true()(ok))

def digit_plain(+x: U32, +ok: {decimal(x) == True{} : Bool}) -> plain(x):
  match x:
    case U32{WCon{a, WCon{b, WCon{c, WCon{d, t}}}}}:
      +top = word_eq(28n, t, digit_prefix(), prefix_eq(Word.cmp(28n, t, digit_prefix()), d, c, b, a, ok))
      %Equal.sym(Word(28n), t, digit_prefix(), top) : plain(with_bits(_, d, c, b, a))
      digit_low(d, c, b, a, E.subst(Word(28n), w => {decimal(with_bits(w, d, c, b, a)) == True{} : Bool},
        t, digit_prefix(), top, ok))

def either(-P: Type, x: Bool, -y: Bool, left: {x == True{} : Bool} -> P,
    right: {y == True{} : Bool} -> P, ok: {Bool.or(x, y) == True{} : Bool}) -> P:
  match x:
    case True{}:
      left({==})
    case False{}:
      right(ok)

# Expose just the test that selected the transition. If none matched, the
# remaining text would have to be accepted starting in NoNum.
def by_test(-P: Type, digit: Bool, dot: Bool, exp: Bool, sign: Bool,
    -d: J.Num, -p: J.Num, -e: J.Num, -s: J.Num,
    on_digit: {digit == True{} : Bool} -> P, on_dot: {dot == True{} : Bool} -> P,
    on_exp: {exp == True{} : Bool} -> P, on_sign: {sign == True{} : Bool} -> P,
    otherwise: {J.NoNum{} == Bool.pick(J.Num, digit, d, Bool.pick(J.Num, dot, p,
      Bool.pick(J.Num, exp, e, Bool.pick(J.Num, sign, s, J.NoNum{})))) : J.Num} -> P) -> P:
  match digit dot exp sign:
    case True{} _ _ _:
      on_digit({==})
    case False{} True{} _ _:
      on_dot({==})
    case False{} False{} True{} _:
      on_exp({==})
    case False{} False{} False{} True{}:
      on_sign({==})
    case False{} False{} False{} False{}:
      otherwise({==})

def rejected(+tail: String, -at: J.Num, number: {J.is_number(tail, at) == True{} : Bool},
    dead: {J.NoNum{} == at : J.Num}) -> Empty:
  no = E.subst(J.Num, n => {J.is_number(tail, n) == False{} : Bool},
    J.NoNum{}, at, dead, L.no_number_stays_none(tail))
  B.false_ne_true()(Equal.trans(Bool, False{}, J.is_number(tail, at), True{},
    Equal.sym(Bool, J.is_number(tail, at), False{}, no), number))

def head_plain(+c: U32, -at: J.Num, tail: String, number: {J.is_number(tail, J.num_step(at, c)) == True{} : Bool}) -> plain(c):
  by_test(plain(c), decimal(c), U32.is_eq(c, 46),
    Bool.or(U32.is_eq(c, 101), U32.is_eq(c, 69)), Bool.or(U32.is_eq(c, 43), U32.is_eq(c, 45)),
    J.num_digit(at, U32.is_eq(c, 48)), J.num_dot(at), J.num_exp(at), J.num_sign(at, U32.is_eq(c, 45)),
    h => digit_plain(c, h),
    literal(c, 46, {==}),
    either(plain(c), U32.is_eq(c, 101), U32.is_eq(c, 69), literal(c, 101, {==}), literal(c, 69, {==})),
    either(plain(c), U32.is_eq(c, 43), U32.is_eq(c, 45), literal(c, 43, {==}), literal(c, 45, {==})),
    dead => Empty.absurd(plain(c), rejected(tail, J.num_step(at, c), number, dead)))

def L.a_number_is_plain(text, at, number):
  match text:
    case SNil{}:
      {==}
    case SCon{Chr{c}, tail}:
      +ok = number
      B.and_eq_true(L.is_plain(J.sort(c)), L.all_plain(tail), head_plain(c, at, tail, ok),
        L.a_number_is_plain(tail, J.num_step(at, c), ok))

def impossible_sort(-s: J.Sort, bad: {False{} == True{} : Bool}) -> {J.Plain{} == s : J.Sort}:
  Empty.absurd({J.Plain{} == s : J.Sort}, B.false_ne_true()(bad))

def plain_sort(s: J.Sort, ok: {L.is_plain(s) == True{} : Bool}) -> {J.Plain{} == s : J.Sort}:
  match s:
    case J.Plain{}:
      {==}
    case J.Space{}:
      impossible_sort(J.Space{}, ok)
    case J.Quote{}:
      impossible_sort(J.Quote{}, ok)
    case J.Comma{}:
      impossible_sort(J.Comma{}, ok)
    case J.Colons{}:
      impossible_sort(J.Colons{}, ok)
    case J.OpenList{}:
      impossible_sort(J.OpenList{}, ok)
    case J.CloseList{}:
      impossible_sort(J.CloseList{}, ok)
    case J.OpenObject{}:
      impossible_sort(J.OpenObject{}, ok)
    case J.CloseObject{}:
      impossible_sort(J.CloseObject{}, ok)
    case J.Backslash{}:
      impossible_sort(J.Backslash{}, ok)
    case J.Control{}:
      impossible_sort(J.Control{}, ok)

# Bare accumulates the consumed prefix in reverse order.
def L.plain_text_is_kept(text, rest, before, stack, plain):
  match text:
    case SNil{}:
      {==}
    case SCon{Chr{c}, tail}:
      +ok = plain
      head = B.eq_true_of_and_left(L.is_plain(J.sort(c)), L.all_plain(tail), ok)
      more = B.eq_true_of_and_right(L.is_plain(J.sort(c)), L.all_plain(tail), ok)
      %plain_sort(J.sort(c), head) :
        {J.run(String.append(tail, rest), J.bare_on(_, c, before, stack)) ==
         J.run(rest, J.At{J.Bare{String.reverse.go(tail, SCon{Chr{c}, before})}, stack, J.JNull{}}) : J.Parse}
      L.plain_text_is_kept(tail, rest, SCon{Chr{c}, before}, stack, more)

def fails(test: Bool, refute: {test == True{} : Bool} -> Empty) -> {False{} == test : Bool}:
  match test:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({False{} == True{} : Bool}, refute({==}))

# Exclude a keyword using only its first character, not the length of text.
def not_keyword(text: String, +k: U32, -suffix: String, number: {L.number_ok(text) == True{} : Bool},
    bad: {J.NoNum{} == J.num_step(J.NStart{}, k) : J.Num}) ->
    {False{} == String.eq(text, SCon{Chr{k}, suffix}) : Bool}:
  match text:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, tail}:
      %fails(U32.is_eq(c, k), same => rejected(tail, J.num_step(J.NStart{}, c), number,
        E.subst(U32, x => {J.NoNum{} == J.num_step(J.NStart{}, x) : J.Num}, k, c,
          Equal.sym(U32, c, k, code_eq(c, k, same)), bad))) : {False{} == String.eq.go(tail, suffix, _) : Bool}
      {==}

def L.a_number_is_a_number(text, number):
  +ok = number
  -n = Bool.pick(Maybe<&2, J.Json>, L.number_ok(text), Some{J.JNumber{text}}, None{})
  -f = Bool.pick(Maybe<&2, J.Json>, String.eq(text, "false"), Some{J.JTruth{False{}}}, n)
  -t = Bool.pick(Maybe<&2, J.Json>, String.eq(text, "true"), Some{J.JTruth{True{}}}, f)
  %not_keyword(text, 110, "ull", ok, {==}) :
    {Bool.pick(Maybe<&2, J.Json>, _, Some{J.JNull{}}, t) == Some{J.JNumber{text}} : Maybe<&2, J.Json>}
  %not_keyword(text, 116, "rue", ok, {==}) :
    {Bool.pick(Maybe<&2, J.Json>, _, Some{J.JTruth{True{}}}, f) == Some{J.JNumber{text}} : Maybe<&2, J.Json>}
  %not_keyword(text, 102, "alse", ok, {==}) :
    {Bool.pick(Maybe<&2, J.Json>, _, Some{J.JTruth{False{}}}, n) == Some{J.JNumber{text}} : Maybe<&2, J.Json>}
  %Equal.sym(Bool, L.number_ok(text), True{}, ok) :
    {Bool.pick(Maybe<&2, J.Json>, _, Some{J.JNumber{text}}, None{}) == Some{J.JNumber{text}} : Maybe<&2, J.Json>}
  {==}
