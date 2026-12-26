import Base
import ./json.bend as J
import ./prompt.bend as P
import ./prompt_laws.bend as L
import 0x922883dfb92864314351fac0bbd64a8f/equal.bend as E
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B

# Strip exactly the original state's width, independently of the following
# text. Both appends are retained because the prefix was built separately.
def strip_header(+s: String, -q: String) -> {L.payload(s, q) == (s ++ "\n</state>\n\n") ++ q : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{_, _}:
      {==}

def take_state(+s: String, -q: String) -> {String.take((s ++ "\n</state>\n\n") ++ q, String.length(s)) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{c, rest}:
      %take_state(rest, q) : {SCon{c, String.take((rest ++ "\n</state>\n\n") ++ q, String.length(rest))} == SCon{c, _} : String}
      {==}

def L.state_is_verbatim(state, question):
  %Equal.sym(String, L.payload(state, question), (state ++ "\n</state>\n\n") ++ question, strip_header(state, question)) : {String.take(_, String.length(state)) == state : String}
  take_state(state, question)

def drop_state(+state: String, -question: String) -> {String.drop((state ++ "\n</state>\n\n") ++ question, String.length(state)) == "\n</state>\n\n" ++ question : String}:
  match state:
    case SNil{}:
      {==}
    case SCon{_, rest}:
      drop_state(rest, question)

def L.question_starts_after_state(state, question):
  %Equal.sym(String, L.payload(state, question), (state ++ "\n</state>\n\n") ++ question, strip_header(state, question)) : {String.drop(_, String.length(state)) == "\n</state>\n\n" ++ question : String}
  drop_state(state, question)

def name_step(n: Bool, s: Bool, -key: String, -q: J.Json, -labels: List<&2, String>, -rest: List<&2, P.Ask>) ->
  {L.names(P.ask_as(n, s, key, q, labels) <> rest) == J.JText{key} <> L.names(rest) : List<&2, J.Json>}:
  match n s:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def L.question_order(fields, labels):
  match fields:
    case J.JField{k, q, rest}:
      %L.question_order(rest, labels) : {L.names(P.asks(J.JField{k, q, rest}, labels)) == J.JText{k} <> _ : List<&2, J.Json>}
      name_step(P.is_type(P.get(q, "type"), "noul"), P.is_type(P.get(q, "type"), "score"), k, q, labels, P.asks(rest, labels))
    case J.JNull{}:
      {==}
    case J.JTruth{_}:
      {==}
    case J.JNumber{_}:
      {==}
    case J.JText{_}:
      {==}
    case J.JList{_}:
      {==}
    case J.JObject{_}:
      {==}
    case J.JItem{_, _}:
      {==}
    case J.JEnd{}:
      {==}

def L.independent_batches(left, right, labels):
  match left:
    case J.JField{k, q, rest}:
      %L.independent_batches(rest, right, labels) : {P.asks(L.followed_by(J.JField{k, q, rest}, right), labels) == P.ask_as(P.is_type(P.get(q, "type"), "noul"), P.is_type(P.get(q, "type"), "score"), k, q, labels) <> _ : List<&2, P.Ask>}
      {==}
    case J.JNull{}:
      {==}
    case J.JTruth{_}:
      {==}
    case J.JNumber{_}:
      {==}
    case J.JText{_}:
      {==}
    case J.JList{_}:
      {==}
    case J.JObject{_}:
      {==}
    case J.JItem{_, _}:
      {==}
    case J.JEnd{}:
      {==}

def L.as_if_asked_alone(before, name, q, after, labels):
  match before:
    case J.JField{_, _, rest}:
      L.as_if_asked_alone(rest, name, q, after, labels)
    case J.JNull{}:
      {==}
    case J.JTruth{_}:
      {==}
    case J.JNumber{_}:
      {==}
    case J.JText{_}:
      {==}
    case J.JList{_}:
      {==}
    case J.JObject{_}:
      {==}
    case J.JItem{_, _}:
      {==}
    case J.JEnd{}:
      {==}

def choices(+fields: J.Json) -> {List.length(&2, P.Option, P.named(fields)) == List.length(&2, J.Json, P.names_of(fields)) : Nat}:
  match fields:
    case J.JField{_, _, rest}:
      E.cong_succ(List.length(&2, P.Option, P.named(rest)), List.length(&2, J.Json, P.names_of(rest)), choices(rest))
    case J.JNull{}:
      {==}
    case J.JTruth{_}:
      {==}
    case J.JNumber{_}:
      {==}
    case J.JText{_}:
      {==}
    case J.JList{_}:
      {==}
    case J.JObject{_}:
      {==}
    case J.JItem{_, _}:
      {==}
    case J.JEnd{}:
      {==}

def levels(+items: J.Json, +i: Nat) -> {List.length(&2, P.Option, P.levels(items, i)) == List.length(&2, J.Json, P.items_of(items)) : Nat}:
  match items:
    case J.JItem{_, rest}:
      E.cong_succ(List.length(&2, P.Option, P.levels(rest, 1n+i)), List.length(&2, J.Json, P.items_of(rest)), levels(rest, 1n+i))
    case J.JNull{}:
      {==}
    case J.JTruth{_}:
      {==}
    case J.JNumber{_}:
      {==}
    case J.JText{_}:
      {==}
    case J.JList{_}:
      {==}
    case J.JObject{_}:
      {==}
    case J.JField{_, _, _}:
      {==}
    case J.JEnd{}:
      {==}

def L.slots_match_answers(noul, score, name, q, labels):
  match noul score:
    case True{} _:
      {==}
    case False{} True{}:
      +xs = P.inside(P.get(q, "criteria"))
      %levels(xs, 0n) : {L.slots(P.score(name, P.entry(P.get(q, "instructions")), P.get(q, "criteria"), labels)) == L.SlotsFor{P.Score{}, P.items_of(xs), _} : L.Slots}
      {==}
    case False{} False{}:
      +xs = P.inside(P.get(q, "criteria"))
      %choices(xs) : {L.slots(P.choice(name, P.entry(P.get(q, "instructions")), P.get(q, "criteria"), labels)) == L.SlotsFor{P.Choice{}, P.names_of(xs), _} : L.Slots}
      {==}

def L.one_line_per_label(labels, options):
  match labels options:
    case Nil{} _:
      {==}
    case _ <> _ Nil{}:
      {==}
    case _ <> more P.Shown{_, _} <> rest:
      %L.one_line_per_label(more, rest) : {1n+List.length(&2, String, P.option_lines(more, rest)) == 1n+_ : Nat}
      {==}

def L.enough_labels_show_all_options(labels, options, enough):
  match labels options:
    case Nil{} Nil{}:
      {==}
    case Nil{} _ <> rest:
      Empty.absurd({0n == 1n+List.length(&2, P.Option, rest) : Nat}, B.false_ne_true()(enough))
    case _ <> _ Nil{}:
      {==}
    case _ <> more P.Shown{_, _} <> rest:
      E.cong_succ(List.length(&2, String, P.option_lines(more, rest)), List.length(&2, P.Option, rest),
        L.enough_labels_show_all_options(more, rest, enough))

def check_one(bad: Bool, -x: String, -xs: List<&2, String>, short: {Nat.is_eq(String.length(x), 2n) == True{} : Bool},
  test: {P.not_one_token(x) == bad : Bool}, ok: {L.checked(xs) == True{} : Bool}) ->
  {L.checked(P.keep_unless(bad, x, xs)) == True{} : Bool}:
  match bad:
    case True{}:
      ok
    case False{}:
      %Equal.sym(Bool, Nat.is_eq(String.length(x), 2n), True{}, short) : {Bool.and(_, Bool.and(Bool.not(P.not_one_token(x)), L.checked(xs))) == True{} : Bool}
      %Equal.sym(Bool, P.not_one_token(x), False{}, test) : {Bool.and(Bool.not(_), L.checked(xs)) == True{} : Bool}
      ok

def check_seconds(+left: Nat, +second: U32, +first: U32) -> {L.checked(P.with_seconds(left, second, first)) == True{} : Bool}:
  match left:
    case 0n:
      {==}
    case 1n+more:
      +x = {SCon{Chr{first}, SCon{Chr{second}, ""}} : String}
      check_one(P.not_one_token(x), x, P.with_seconds(more, (second + 1 : U32), first), {==}, {==}, check_seconds(more, (second + 1 : U32), first))

def check_both(+xs: List<&2, String>, -ys: List<&2, String>, +first: {L.checked(xs) == True{} : Bool}, second: {L.checked(ys) == True{} : Bool}) ->
  {L.checked(List.append(&2, String, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      second
    case x <> rest:
      +len = Nat.is_eq(String.length(x), 2n)
      +good = Bool.not(P.not_one_token(x))
      +tail = B.eq_true_of_and_right(len, Bool.and(good, L.checked(rest)), first)
      B.and_eq_true(len, Bool.and(good, L.checked(List.append(&2, String, rest, ys))),
        B.eq_true_of_and_left(len, Bool.and(good, L.checked(rest)), first),
        B.and_eq_true(good, L.checked(List.append(&2, String, rest, ys)), B.eq_true_of_and_left(good, L.checked(rest), tail),
          check_both(rest, ys, B.eq_true_of_and_right(good, L.checked(rest), tail), second)))

def L.pair_labels_are_checked(left, first):
  match left:
    case 0n:
      {==}
    case 1n+more:
      check_both(P.with_seconds(26n, 65, first), P.pairs(more, (first + 1 : U32)), check_seconds(26n, 65, first), L.pair_labels_are_checked(more, (first + 1 : U32)))
