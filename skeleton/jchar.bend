import Base
import ./json_laws.bend as L
import ./json.bend as J
import ./jchar_word.bend as W
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B

def or_false_left(a: Bool, -b: Bool, no: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      no

def or_false_right(a: Bool, -b: Bool, no: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      no
    case True{}:
      Empty.absurd({b == False{} : Bool}, B.true_ne_false()(no))

# Only a pending high surrogate could make push combine two characters.
def L.solid_text_grows(text, c, whole):
  match text:
    case SNil{}:
      {==}
    case SCon{Chr{last}, rest}:
      head = B.eq_true_of_and_left(Bool.not(L.is_half(last)), L.solid(rest), whole)
      not_high = or_false_left(J.is_high(last), J.is_low(last), B.eq_false_of_not_eq_true(L.is_half(last), head))
      %Equal.sym(Bool, J.is_high(last), False{}, not_high) : {J.push_on(_, c, last, rest) == SCon{Chr{c}, SCon{Chr{last}, rest}} : String}
      {==}

# Expose the tests in sort_mark. Inside a string, punctuation other than
# double quote and backslash has exactly the same effect as Plain.
def marks(q: Bool, bs: Bool, comma: Bool, colon: Bool, lb: Bool, rb: Bool, lc: Bool, rc: Bool) -> J.Sort:
  Bool.pick(J.Sort, q, J.Quote{},
    Bool.pick(J.Sort, comma, J.Comma{},
      Bool.pick(J.Sort, colon, J.Colons{},
        Bool.pick(J.Sort, lb, J.OpenList{},
          Bool.pick(J.Sort, bs, J.Backslash{},
            Bool.pick(J.Sort, rb, J.CloseList{},
              Bool.pick(J.Sort, lc, J.OpenObject{},
                Bool.pick(J.Sort, rc, J.CloseObject{}, J.Plain{}))))))))

def puts(s: J.Sort, +c: U32, +key: Bool, +text: String, +stack: List<&2, J.Frame>) -> Type:
  {J.chars(s, c, key, text, stack) == L.in_text(key, J.push(text, c), stack) : J.Parse}

def punctuation(q: Bool, bs: Bool, comma: Bool, colon: Bool, lb: Bool, rb: Bool, lc: Bool, rc: Bool,
    -c: U32, -key: Bool, -text: String, -stack: List<&2, J.Frame>,
    no_quote: {q == False{} : Bool}, no_backslash: {bs == False{} : Bool}) ->
    puts(marks(q, bs, comma, colon, lb, rb, lc, rc), c, key, text, stack):
  match q bs comma colon lb rb lc rc:
    case True{} _ _ _ _ _ _ _:
      Empty.absurd(puts(J.Quote{}, c, key, text, stack), B.true_ne_false()(no_quote))
    case False{} True{} a b d e f g:
      Empty.absurd(puts(marks(False{}, True{}, a, b, d, e, f, g), c, key, text, stack), B.true_ne_false()(no_backslash))
    case False{} False{} True{} _ _ _ _ _:
      {==}
    case False{} False{} False{} True{} _ _ _ _:
      {==}
    case False{} False{} False{} False{} True{} _ _ _:
      {==}
    case False{} False{} False{} False{} False{} True{} _ _:
      {==}
    case False{} False{} False{} False{} False{} False{} True{} _:
      {==}
    case False{} False{} False{} False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{} False{} False{} False{}:
      {==}

# Of the characters at or below 32, the only non-control is space.
def at_boundary(order: Cmp, large: {Cmp.is_lt(order) == False{} : Bool}, low: {Cmp.is_le(order) == True{} : Bool}) ->
    {Cmp.is_eq(order) == True{} : Bool}:
  match order:
    case LT{}:
      Equal.sym(Bool, True{}, False{}, large)
    case EQ{}:
      {==}
    case GT{}:
      low

def plain(low: Bool, +c: U32, -key: Bool, -text: String, -stack: List<&2, J.Frame>,
    test: {U32.is_le(c, 32) == low : Bool}, large: {U32.is_lt(c, 32) == False{} : Bool},
    no_quote: {U32.is_eq(c, 34) == False{} : Bool}, no_backslash: {U32.is_eq(c, 92) == False{} : Bool}) ->
    puts(J.sort_if(low, c), c, key, text, stack):
  match low:
    case True{}:
      space = W.eq(c, 32, at_boundary(U32.cmp(c, 32), large, test))
      %Equal.sym(U32, c, 32, space) : puts(J.sort_low(_), _, key, text, stack)
      {==}
    case False{}:
      punctuation(U32.is_eq(c, 34), U32.is_eq(c, 92), U32.is_eq(c, 44), U32.is_eq(c, 58),
        U32.is_eq(c, 91), U32.is_eq(c, 93), U32.is_eq(c, 123), U32.is_eq(c, 125),
        c, key, text, stack, no_quote, no_backslash)

def L.a_plain_character_is_read(c, rest, is_key, text, stack, large, no_quote, no_backslash, whole):
  %L.solid_text_grows(text, c, whole) : {J.step(L.in_text(is_key, text, stack), c) == L.in_text(is_key, _, stack) : J.Parse}
  plain(U32.is_le(c, 32), c, is_key, text, stack, {==}, large, no_quote, no_backslash)

def escaped_mark(q: Bool, +c: U32, -key: Bool, -text: String, -stack: List<&2, J.Frame>,
    test: {U32.is_eq(c, 34) == q : Bool}, mark: {Bool.or(q, U32.is_eq(c, 92)) == True{} : Bool}) ->
    {J.escape(J.escaped(c), key, text, stack) == L.in_text(key, J.push(text, c), stack) : J.Parse}:
  match q:
    case True{}:
      %Equal.sym(U32, c, 34, W.eq(c, 34, test)) : {J.escape(J.escaped(_), key, text, stack) == L.in_text(key, J.push(text, _), stack) : J.Parse}
      {==}
    case False{}:
      %Equal.sym(U32, c, 92, W.eq(c, 92, mark)) : {J.escape(J.escaped(_), key, text, stack) == L.in_text(key, J.push(text, _), stack) : J.Parse}
      {==}

def L.an_escaped_mark_is_read(c, is_key, text, stack, mark, whole):
  %L.solid_text_grows(text, c, whole) : {J.escape(J.escaped(c), is_key, text, stack) == L.in_text(is_key, _, stack) : J.Parse}
  escaped_mark(U32.is_eq(c, 34), c, is_key, text, stack, {==}, mark)

def digit_round_trip(x: U32) -> Type:
  {J.digit(Char.to_u32(J.hex_digit(x))) == x : U32}

def digit_bits(a: Bool, b: Bool, c: Bool, d: Bool) ->
    digit_round_trip(W.four(a, b, c, d, Word.zero(28n))):
  match a b c d:
    case False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{}:
      {==}

def L.a_digit_is_read(x, small):
  W.below16(digit_round_trip, x, small, digit_bits)

# Keep the suffix and parser state arbitrary while reducing each encoding,
# including both the short escapes and the four-digit \u escapes.
def read_low(x: U32, rest: String, key: Bool, text: String, stack: List<&2, J.Frame>) -> Type:
  {J.run(J.quote_low(x, rest), L.in_text(key, text, stack)) ==
    J.run(rest, L.in_text(key, J.push(text, x), stack)) : J.Parse}

def control_bits(-rest: String, -key: Bool, -text: String, -stack: List<&2, J.Frame>,
    a: Bool, b: Bool, c: Bool, d: Bool, e: Bool) ->
    read_low(W.four(a, b, c, d, WCon{e, Word.zero(27n)}), rest, key, text, stack):
  match a b c d e:
    case False{} False{} False{} False{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{}:
      {==}

def L.a_control_character_is_read(c, rest, is_key, text, stack, small, whole):
  %L.solid_text_grows(text, c, whole) : {J.run(J.quote_low(c, rest), L.in_text(is_key, text, stack)) == J.run(rest, L.in_text(is_key, _, stack)) : J.Parse}
  W.below32(x => read_low(x, rest, is_key, text, stack), c, small, control_bits(rest, is_key, text, stack))

# Follow the writer's two decisions, then run the same suffix from the
# equal states proved by the one-step or two-step character laws.
def read_mark(mark: Bool, +c: U32, +rest: String, +key: Bool, +text: String, +stack: List<&2, J.Frame>,
    large: {U32.is_lt(c, 32) == False{} : Bool},
    +test: {Bool.or(U32.is_eq(c, 34), U32.is_eq(c, 92)) == mark : Bool}, whole: {L.solid(text) == True{} : Bool}) ->
    {J.run(J.quote_mark(mark, c, rest), L.in_text(key, text, stack)) == J.run(rest, L.in_text(key, SCon{Chr{c}, text}, stack)) : J.Parse}:
  match mark:
    case True{}:
      %L.an_escaped_mark_is_read(c, key, text, stack, test, whole) : {J.run(rest, J.step(J.step(L.in_text(key, text, stack), 92), c)) == J.run(rest, _) : J.Parse}
      {==}
    case False{}:
      nq = or_false_left(U32.is_eq(c, 34), U32.is_eq(c, 92), test)
      nb = or_false_right(U32.is_eq(c, 34), U32.is_eq(c, 92), test)
      %L.a_plain_character_is_read(c, rest, key, text, stack, large, nq, nb, whole) : {J.run(rest, J.step(L.in_text(key, text, stack), c)) == J.run(rest, _) : J.Parse}
      {==}

def read_one(low: Bool, +c: U32, +rest: String, +key: Bool, +text: String, +stack: List<&2, J.Frame>,
    test: {U32.is_lt(c, 32) == low : Bool}, whole: {L.solid(text) == True{} : Bool}) ->
    {J.run(J.quote_one(low, c, rest), L.in_text(key, text, stack)) == J.run(rest, L.in_text(key, SCon{Chr{c}, text}, stack)) : J.Parse}:
  match low:
    case True{}:
      L.a_control_character_is_read(c, rest, key, text, stack, test, whole)
    case False{}:
      read_mark(Bool.or(U32.is_eq(c, 34), U32.is_eq(c, 92)), c, rest, key, text, stack, test, {==}, whole)

def L.any_character_is_read(c, rest, is_key, text, stack, whole):
  read_one(U32.is_lt(c, 32), c, rest, is_key, text, stack, {==}, whole)
