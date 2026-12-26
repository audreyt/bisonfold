# A JSON string is read into a reversed accumulator. A whole character
# never joins the previous one to form a surrogate pair.
import Base
import ./json.bend as J
import ./json_laws.bend as L
import ./jchar.bend as Ch
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B

def twice_yes(a: Bool, e: {a == True{} : Bool}, -P: Type,
  f: {a == True{} : Bool} -> {a == True{} : Bool} -> P) -> P:
  match a:
    case True{}:
      f({==}, {==})
    case False{}:
      Empty.absurd(P, B.false_ne_true(e))

def both(a: Bool, -b: Bool, e: {Bool.and(a, b) == True{} : Bool}, -P: Type,
  f: {a == True{} : Bool} -> {b == True{} : Bool} -> P) -> P:
  match a:
    case True{}:
      f({==}, e)
    case False{}:
      Empty.absurd(P, B.false_ne_true(e))

def L.a_text_is_read(text, rest, is_key, before, stack, whole, whole_before):
  match text:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      twice_yes(L.solid(before), whole_before,
        {J.run(J.quote_all(SCon{Chr{c}, t}, rest), L.in_text(is_key, before, stack)) ==
          J.run(rest, J.end_text(is_key, String.reverse.go(t, SCon{Chr{c}, before}), stack)) : J.Parse},
        one => two => Equal.trans(J.Parse,
          J.run(J.quote_all(SCon{Chr{c}, t}, rest), L.in_text(is_key, before, stack)),
          J.run(J.quote_all(t, rest), L.in_text(is_key, SCon{Chr{c}, before}, stack)),
          J.run(rest, J.end_text(is_key, String.reverse.go(t, SCon{Chr{c}, before}), stack)),
          L.any_character_is_read(c, J.quote_all(t, rest), is_key, before, stack, one),
          both(Bool.not(L.is_half(c)), L.solid(t), whole,
            {J.run(J.quote_all(t, rest), L.in_text(is_key, SCon{Chr{c}, before}, stack)) ==
              J.run(rest, J.end_text(is_key, String.reverse.go(t, SCon{Chr{c}, before}), stack)) : J.Parse},
            head => tail => L.a_text_is_read(t, rest, is_key, SCon{Chr{c}, before}, stack, tail,
              B.and_eq_true(Bool.not(L.is_half(c)), L.solid(before), head, two)))))

def L.turned_text_is_solid(text, before, whole, whole_before):
  match text:
    case SNil{}:
      whole_before
    case SCon{Chr{+c}, +t}:
      both(Bool.not(L.is_half(c)), L.solid(t), whole,
        {L.solid(String.reverse.go(t, SCon{Chr{c}, before})) == True{} : Bool},
        head => tail => L.turned_text_is_solid(t, SCon{Chr{c}, before}, tail,
          B.and_eq_true(Bool.not(L.is_half(c)), L.solid(before), head, whole_before)))

def unchanged(s: String, h: {L.solid(s) == True{} : Bool}) ->
  {J.finish(s) == String.reverse(s) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      head = B.eq_true_of_and_left(Bool.not(L.is_half(c)), L.solid(t), h)
      %B.eq_false_of_not_eq_true(L.is_half(c), head) :
        {J.finish(SCon{Chr{c}, t}) == String.reverse(SCon{Chr{Bool.pick(U32, _, 65533, c)}, t}) : String}
      {==}

def reverse_twice(s: String, a: String, -b: String) ->
  {String.reverse.go(String.reverse.go(s, a), b) == String.reverse.go(a, s ++ b) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{c, t}:
      reverse_twice(t, SCon{c, a}, b)

def empty_right(s: String) -> {s ++ "" == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{c, t}:
      Equal.cong(String, String, x => SCon{c, x}, t ++ "", t, empty_right(t))

def twice(+s: String) -> {String.reverse(String.reverse(s)) == s : String}:
  Equal.trans(String, String.reverse(String.reverse(s)), s ++ "", s, reverse_twice(s, "", ""), empty_right(s))

def L.a_text_is_finished(text, whole):
  Equal.trans(String, J.finish(String.reverse(text)), String.reverse(String.reverse(text)), text,
    unchanged(String.reverse(text), L.turned_text_is_solid(text, "", whole, {==})), twice(text))
