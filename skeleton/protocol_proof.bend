import Base
import ./json.bend as J
import ./prompt.bend as P
import ./prompt_laws.bend as A
import ./prompt_proof.bend as PromptProof
import ./kernel.bend as K
import ./protocol.bend as Q
import ./protocol_laws.bend as L
import ./pproof_common.bend as C
import 0x922883dfb92864314351fac0bbd64a8f/equal.bend as E
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B

def count(+xs: J.Json, +n: Nat) -> {Q.length(xs, n) == Nat.add(L.size(xs), n) : Nat}:
  match xs:
    case J.JField{_, _, rest}:
      Equal.trans(Nat, Q.length(rest, 1n+n), Nat.add(L.size(rest), 1n+n), 1n+Nat.add(L.size(rest), n),
        count(rest, 1n+n), C.add_next(L.size(rest), n))
    case J.JItem{_, rest}:
      Equal.trans(Nat, Q.length(rest, 1n+n), Nat.add(L.size(rest), 1n+n), 1n+Nat.add(L.size(rest), n),
        count(rest, 1n+n), C.add_next(L.size(rest), n))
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
    case J.JEnd{}:
      {==}

def fits(+value: J.Json, -limit: Nat) -> {Q.fits(value, limit) == L.in_range(L.size(P.inside(value)), limit) : Bool}:
  +xs = P.inside(value)
  %C.add_zero(L.size(xs)) : {Q.fits(value, limit) == L.in_range(_, limit) : Bool}
  %count(xs, 0n) : {Q.fits(value, limit) == L.in_range(_, limit) : Bool}
  {==}

# A diagnostic can only make an otherwise clean list fail. A successful
# check leaves the entire result of the remaining validation intact.
def require(ok: Bool, -path: List<&2, String>, -msg: String, -rest: List<&2, J.Json>) ->
  {L.clean(Q.problem_if(Bool.not(ok), path, msg, rest)) == Bool.and(ok, L.clean(rest)) : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def forbid(bad: Bool, -path: List<&2, String>, -msg: String, -rest: List<&2, J.Json>) ->
  {L.clean(Q.problem_if(bad, path, msg, rest)) == Bool.and(Bool.not(bad), L.clean(rest)) : Bool}:
  match bad:
    case True{}:
      {==}
    case False{}:
      {==}

def noul(+x: J.Json) -> {Bool.or(Q.is_null(x), Q.is_object(x)) == L.noul_ok(x) : Bool}:
  match x:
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
    case J.JField{_, _, _}:
      {==}
    case J.JEnd{}:
      {==}

def choice(+x: J.Json) -> {Bool.and(Bool.and(Q.is_object(x), Q.fits(x, 256n)), Bool.not(Q.repeats(P.inside(x)))) == L.choice_ok(x) : Bool}:
  match x:
    case J.JObject{fields}:
      %fits(J.JObject{fields}, 256n) : {Bool.and(Q.fits(J.JObject{fields}, 256n), Bool.not(Q.repeats(fields))) == Bool.and(_, Bool.not(Q.repeats(fields))) : Bool}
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
    case J.JItem{_, _}:
      {==}
    case J.JField{_, _, _}:
      {==}
    case J.JEnd{}:
      {==}

def score(+x: J.Json) -> {Bool.and(Q.is_list(x), Q.fits(x, 256n)) == L.score_ok(x) : Bool}:
  match x:
    case J.JList{items}:
      fits(J.JList{items}, 256n)
    case J.JNull{}:
      {==}
    case J.JTruth{_}:
      {==}
    case J.JNumber{_}:
      {==}
    case J.JText{_}:
      {==}
    case J.JObject{_}:
      {==}
    case J.JItem{_, _}:
      {==}
    case J.JField{_, _, _}:
      {==}
    case J.JEnd{}:
      {==}

def check_choice(+name: String, +x: J.Json, -rest: List<&2, J.Json>) ->
  {L.clean(Q.question_problems(Q.Known{P.Choice{}}, name, x, rest)) == Bool.and(L.choice_ok(x), L.clean(rest)) : Bool}:
  +ok = Bool.and(Q.is_object(x), Q.fits(x, 256n))
  +dup = Q.repeats(P.inside(x))
  +path = {["questions", name, "criteria"] : List<&2, String>}
  +msg = {"the options must have different names" : String}
  %choice(x) : {L.clean(Q.question_problems(Q.Known{P.Choice{}}, name, x, rest)) == Bool.and(_, L.clean(rest)) : Bool}
  %B.and_assoc_sym(ok, Bool.not(dup), L.clean(rest)) : {L.clean(Q.question_problems(Q.Known{P.Choice{}}, name, x, rest)) == _ : Bool}
  %forbid(dup, path, msg, rest) : {L.clean(Q.question_problems(Q.Known{P.Choice{}}, name, x, rest)) == Bool.and(ok, _) : Bool}
  require(ok, path, "choice criteria must be an object with 1 to 256 options", Q.problem_if(dup, path, msg, rest))

def one(n: Bool, c: Bool, s: Bool, +name: String, +x: J.Json, -rest: List<&2, J.Json>) ->
  {L.clean(Q.question_problems(Bool.pick(Q.Wants, n, Q.Known{P.Noul{}}, Bool.pick(Q.Wants, c, Q.Known{P.Choice{}}, Bool.pick(Q.Wants, s, Q.Known{P.Score{}}, Q.Unknown{}))), name, x, rest)) == Bool.and(L.allowed(n, c, s, x), L.clean(rest)) : Bool}:
  match n c s:
    case True{} _ _:
      %noul(x) : {L.clean(Q.question_problems(Q.Known{P.Noul{}}, name, x, rest)) == Bool.and(_, L.clean(rest)) : Bool}
      require(Bool.or(Q.is_null(x), Q.is_object(x)), ["questions", name, "criteria"], "noul criteria must be an object", rest)
    case False{} True{} _:
      check_choice(name, x, rest)
    case False{} False{} True{}:
      %score(x) : {L.clean(Q.question_problems(Q.Known{P.Score{}}, name, x, rest)) == Bool.and(_, L.clean(rest)) : Bool}
      require(Bool.and(Q.is_list(x), Q.fits(x, 256n)), ["questions", name, "criteria"], "score criteria must be an array of 1 to 256 levels", rest)
    case False{} False{} False{}:
      {==}

def every(+fields: J.Json) -> {L.clean(Q.questions_problems(fields)) == L.all_ok(fields) : Bool}:
  match fields:
    case J.JField{name, q, rest}:
      +said = P.get(q, "type")
      +x = P.get(q, "criteria")
      %every(rest) : {L.clean(Q.questions_problems(J.JField{name, q, rest})) == Bool.and(L.question_ok(said, x), _) : Bool}
      one(P.is_type(said, "noul"), P.is_type(said, "choice"), P.is_type(said, "score"), name, x, Q.questions_problems(rest))
    case J.JNull{}:
      {==}
    case J.JTruth{_}:
      {==}
    case J.JNumber{_}:
      {==}
    case J.JText{_}:
      {==}
    case J.JObject{_}:
      {==}
    case J.JList{_}:
      {==}
    case J.JItem{_, _}:
      {==}
    case J.JEnd{}:
      {==}

def group(ok: Bool, +fields: J.Json) ->
  {L.clean(Q.body_problems(ok, J.JObject{fields})) == Bool.and(ok, Bool.and(Bool.not(Q.repeats(fields)), L.all_ok(fields))) : Bool}:
  match ok:
    case False{}:
      {==}
    case True{}:
      %every(fields) : {L.clean(Q.body_problems(True{}, J.JObject{fields})) == Bool.and(Bool.not(Q.repeats(fields)), _) : Bool}
      forbid(Q.repeats(fields), ["questions"], "the questions must have different names", Q.questions_problems(fields))

def issues(+x: J.Json) -> List<&2, J.Json>:
  Q.body_problems(Bool.and(Q.is_object(x), Q.fits(x, 64n)), x)

def questions(+x: J.Json) -> {L.clean(issues(x)) == L.questions_ok(x) : Bool}:
  match x:
    case J.JObject{fields}:
      %fits(J.JObject{fields}, 64n) : {L.clean(issues(J.JObject{fields})) == Bool.and(_, Bool.and(Bool.not(Q.repeats(fields)), L.all_ok(fields))) : Bool}
      group(Q.fits(J.JObject{fields}, 64n), fields)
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
    case J.JItem{_, _}:
      {==}
    case J.JField{_, _, _}:
      {==}
    case J.JEnd{}:
      {==}

def state(+x: J.Json) -> {Bool.or(Q.is_text(x), Bool.or(Q.is_object(x), Q.is_list(x))) == L.state_ok(x) : Bool}:
  match x:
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
    case J.JField{_, _, _}:
      {==}
    case J.JEnd{}:
      {==}

def L.validation_is_exact(body):
  match body:
    case J.JObject{fields}:
      +s = P.get_in(fields, "state")
      +qs = P.get_in(fields, "questions")
      +ok = Bool.or(Q.is_text(s), Bool.or(Q.is_object(s), Q.is_list(s)))
      Equal.trans(Bool, L.clean(Q.problems(J.JObject{fields})), Bool.and(ok, L.clean(issues(qs))), Bool.and(L.state_ok(s), L.questions_ok(qs)),
        require(ok, ["state"], "state must be a string, object, or array", issues(qs)),
        E.cong2(Bool, Bool, Bool, Bool.and, ok, L.state_ok(s), L.clean(issues(qs)), L.questions_ok(qs), state(s), questions(qs)))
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
    case J.JItem{_, _}:
      {==}
    case J.JField{_, _, _}:
      {==}
    case J.JEnd{}:
      {==}

# --- Duplicates and error accumulation -------------------------------------

def here(+key: String, -rest: J.Json) -> {Bool.or(String.eq(key, key), Q.has(rest, key)) == True{} : Bool}:
  %Equal.sym(Bool, String.eq(key, key), True{}, C.string_same(key)) : {Bool.or(_, Q.has(rest, key)) == True{} : Bool}
  {==}

def later(+prefix: J.Json, +key: String, -v: J.Json, -rest: J.Json) ->
  {Q.has(A.followed_by(prefix, J.JField{key, v, rest}), key) == True{} : Bool}:
  match prefix:
    case J.JField{k, _, more}:
      %Equal.sym(Bool, Q.has(A.followed_by(more, J.JField{key, v, rest}), key), True{}, later(more, key, v, rest)) : {Bool.or(String.eq(k, key), _) == True{} : Bool}
      B.or_true(String.eq(k, key))
    case J.JNull{}:
      here(key, rest)
    case J.JTruth{_}:
      here(key, rest)
    case J.JNumber{_}:
      here(key, rest)
    case J.JText{_}:
      here(key, rest)
    case J.JList{_}:
      here(key, rest)
    case J.JObject{_}:
      here(key, rest)
    case J.JItem{_, _}:
      here(key, rest)
    case J.JEnd{}:
      here(key, rest)

def duplicate(+key: String, +middle: J.Json, +y: J.Json, +right: J.Json) ->
  {Bool.or(Q.has(A.followed_by(middle, J.JField{key, y, right}), key), Q.repeats(A.followed_by(middle, J.JField{key, y, right}))) == True{} : Bool}:
  +xs = A.followed_by(middle, J.JField{key, y, right})
  %Equal.sym(Bool, Q.has(xs, key), True{}, later(middle, key, y, right)) : {Bool.or(_, Q.repeats(xs)) == True{} : Bool}
  {==}

def L.duplicate_names_are_detected(left, key, x, middle, y, right):
  match left:
    case J.JField{k, _, more}:
      +xs = L.twice(more, key, x, middle, y, right)
      %Equal.sym(Bool, Q.repeats(xs), True{}, L.duplicate_names_are_detected(more, key, x, middle, y, right)) : {Bool.or(Q.has(xs, k), _) == True{} : Bool}
      B.or_true(Q.has(xs, k))
    case J.JNull{}:
      duplicate(key, middle, y, right)
    case J.JTruth{_}:
      duplicate(key, middle, y, right)
    case J.JNumber{_}:
      duplicate(key, middle, y, right)
    case J.JText{_}:
      duplicate(key, middle, y, right)
    case J.JList{_}:
      duplicate(key, middle, y, right)
    case J.JObject{_}:
      duplicate(key, middle, y, right)
    case J.JItem{_, _}:
      duplicate(key, middle, y, right)
    case J.JEnd{}:
      duplicate(key, middle, y, right)

def L.repeated_questions_are_rejected(state, fields, repeated):
  +body = {J.JObject{J.JField{"state", state, J.JField{"questions", J.JObject{fields}, J.JEnd{}}}} : J.Json}
  +ok = L.in_range(L.size(fields), 64n)
  %Equal.sym(Bool, L.clean(Q.problems(body)), L.valid(body), L.validation_is_exact(body)) : {_ == False{} : Bool}
  %Equal.sym(Bool, Q.repeats(fields), True{}, repeated) : {Bool.and(L.state_ok(state), Bool.and(ok, Bool.and(Bool.not(_), L.all_ok(fields)))) == False{} : Bool}
  %Equal.sym(Bool, Bool.and(ok, False{}), False{}, B.and_false(ok)) : {Bool.and(L.state_ok(state), _) == False{} : Bool}
  B.and_false(L.state_ok(state))

def append_if(bad: Bool, -where_: List<&2, String>, -why: String, -xs: List<&2, J.Json>, -ys: List<&2, J.Json>) ->
  {Q.problem_if(bad, where_, why, List.append(&2, J.Json, xs, ys)) == List.append(&2, J.Json, Q.problem_if(bad, where_, why, xs), ys) : List<&2, J.Json>}:
  match bad:
    case False{}:
      {==}
    case True{}:
      {==}

def append_one(w: Q.Wants, +key: String, +x: J.Json, +xs: List<&2, J.Json>, +ys: List<&2, J.Json>) ->
  {Q.question_problems(w, key, x, List.append(&2, J.Json, xs, ys)) == List.append(&2, J.Json, Q.question_problems(w, key, x, xs), ys) : List<&2, J.Json>}:
  match w:
    case Q.Unknown{}:
      {==}
    case Q.Known{P.Noul{}}:
      append_if(Bool.not(Bool.or(Q.is_null(x), Q.is_object(x))), ["questions", key, "criteria"], "noul criteria must be an object", xs, ys)
    case Q.Known{P.Score{}}:
      append_if(Bool.not(Bool.and(Q.is_list(x), Q.fits(x, 256n))), ["questions", key, "criteria"], "score criteria must be an array of 1 to 256 levels", xs, ys)
    case Q.Known{P.Choice{}}:
      +bad = Bool.not(Bool.and(Q.is_object(x), Q.fits(x, 256n)))
      +dup = Q.repeats(P.inside(x))
      +path = {["questions", key, "criteria"] : List<&2, String>}
      +reason = {"choice criteria must be an object with 1 to 256 options" : String}
      +msg = {"the options must have different names" : String}
      %append_if(bad, path, reason, Q.problem_if(dup, path, msg, xs), ys) : {Q.question_problems(Q.Known{P.Choice{}}, key, x, List.append(&2, J.Json, xs, ys)) == _ : List<&2, J.Json>}
      %append_if(dup, path, msg, xs, ys) : {Q.question_problems(Q.Known{P.Choice{}}, key, x, List.append(&2, J.Json, xs, ys)) == Q.problem_if(bad, path, reason, _) : List<&2, J.Json>}
      {==}

def L.all_question_errors_survive(left, right):
  match left:
    case J.JField{k, q, more}:
      +w = Q.wants(P.get(q, "type"))
      +x = P.get(q, "criteria")
      %append_one(w, k, x, Q.questions_problems(more), Q.questions_problems(right)) : {Q.questions_problems(A.followed_by(J.JField{k, q, more}, right)) == _ : List<&2, J.Json>}
      %L.all_question_errors_survive(more, right) : {Q.questions_problems(A.followed_by(J.JField{k, q, more}, right)) == Q.question_problems(w, k, x, _) : List<&2, J.Json>}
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

def L.unknown_type_location(name, q, tail, unknown):
  %unknown : {Q.questions_problems(J.JField{name, q, tail}) == Q.question_problems(_, name, P.get(q, "criteria"), Q.questions_problems(tail)) : List<&2, J.Json>}
  {==}

def read_list(+xs: List<&2, J.Json>) -> {P.items_of(Q.list(xs)) == xs : List<&2, J.Json>}:
  match xs:
    case Nil{}:
      {==}
    case first <> more:
      %read_list(more) : {first <> P.items_of(Q.list(more)) == first <> _ : List<&2, J.Json>}
      {==}

def L.problem_path_round_trip(path, message):
  read_list(J.JText{"body"} <> Q.texts(path))

# --- From a list of questions to a list of answers ---------------------------

def answer_keys(+asks: List<&2, P.Ask>, +rows: List<&2, List<&2, Nat>>, +places: Nat) ->
  {P.names_of(Q.answers(asks, rows, places)) == A.names(asks) : List<&2, J.Json>}:
  match asks:
    case Nil{}:
      {==}
    case P.Asked{k, _, _, _, _} <> rest:
      %answer_keys(rest, List.tail(&2, List<&2, Nat>, rows), places) : {J.JText{k} <> P.names_of(Q.answers(rest, List.tail(&2, List<&2, Nat>, rows), places)) == J.JText{k} <> _ : List<&2, J.Json>}
      {==}

def L.answer_names_follow_request(fields, labels, rows, places):
  %A.question_order(fields, labels) : {P.names_of(Q.answers(P.asks(fields, labels), rows, places)) == _ : List<&2, J.Json>}
  answer_keys(P.asks(fields, labels), rows, places)

def answer_size(+asks: List<&2, P.Ask>, +rows: List<&2, List<&2, Nat>>, +places: Nat) ->
  {L.size(Q.answers(asks, rows, places)) == List.length(&2, J.Json, P.names_of(Q.answers(asks, rows, places))) : Nat}:
  match asks:
    case Nil{}:
      {==}
    case _ <> rest:
      +tail = List.tail(&2, List<&2, Nat>, rows)
      %answer_size(rest, tail, places) : {1n+L.size(Q.answers(rest, tail, places)) == 1n+_ : Nat}
      {==}

def L.one_answer_per_question(fields, labels, rows, places):
  +asks = P.asks(fields, labels)
  +out = Q.answers(asks, rows, places)
  %L.answer_names_follow_request(fields, labels, rows, places) : {Q.length(out, 0n) == List.length(&2, J.Json, _) : Nat}
  E.trans3(Nat, Q.length(out, 0n), Nat.add(L.size(out), 0n), L.size(out), List.length(&2, J.Json, P.names_of(out)),
    count(out, 0n), C.add_zero(L.size(out)), answer_size(asks, rows, places))

def L.same_answer_as_alone(before, earlier, ask, row, after, later, places, aligned):
  match before earlier:
    case Nil{} Nil{}:
      {==}
    case Nil{} prev <> rows:
      Empty.absurd({L.field_at(Q.answers(ask <> after, prev <> List.append(&2, List<&2, Nat>, rows, row <> later), places), 0n) == Q.answers([ask], [row], places) : J.Json},
        C.zero_ne_next(List.length(&2, List<&2, Nat>, rows), aligned))
    case prev <> asks Nil{}:
      +n = List.length(&2, P.Ask, asks)
      Empty.absurd({L.field_at(Q.answers(prev <> List.append(&2, P.Ask, asks, ask <> after), row <> later, places), 1n+n) == Q.answers([ask], [row], places) : J.Json},
        C.zero_ne_next(n, Equal.sym(Nat, 1n+n, 0n, aligned)))
    case _ <> asks _ <> rows:
      L.same_answer_as_alone(asks, rows, ask, row, after, later, places, C.cancel(List.length(&2, P.Ask, asks), List.length(&2, List<&2, Nat>, rows), aligned))

# --- Probabilities in their original order ----------------------------------

def L.choice_probability_keys(names, ps, places):
  match names ps:
    case Nil{} _:
      {==}
    case _ <> _ Nil{}:
      {==}
    case name <> rest _ <> more:
      %L.choice_probability_keys(rest, more, places) : {J.JText{name} <> P.names_of(Q.by_name(Q.texts(rest), more, places)) == J.JText{name} <> _ : List<&2, J.Json>}
      {==}

def L.choice_probability_values(names, ps, places):
  match names ps:
    case Nil{} Nil{}:
      {==}
    case Nil{} _ <> _:
      {==}
    case _ <> _ Nil{}:
      {==}
    case _ <> rest p <> more:
      %L.choice_probability_values(rest, more, places) : {Q.decimal(places, p) <> L.values(Q.by_name(Q.texts(rest), more, places)) == Q.decimal(places, p) <> _ : List<&2, J.Json>}
      {==}

def L.score_legend_preserves_levels(levels, start):
  match levels:
    case Nil{}:
      {==}
    case x <> rest:
      %L.score_legend_preserves_levels(rest, 1n+start) : {x <> L.values(Q.legend(rest, 1n+start)) == x <> _ : List<&2, J.Json>}
      {==}

def L.score_probabilities_match_legend(levels, ps, start, places, aligned):
  match levels ps:
    case Nil{} Nil{}:
      {==}
    case Nil{} p <> more:
      Empty.absurd({P.names_of(Q.by_level(p <> more, start, places)) == Nil{} : List<&2, J.Json>}, C.zero_ne_next(List.length(&2, Nat, more), aligned))
    case x <> rest Nil{}:
      +n = List.length(&2, J.Json, rest)
      Empty.absurd({Nil{} == P.names_of(Q.legend(x <> rest, start)) : List<&2, J.Json>}, C.zero_ne_next(n, Equal.sym(Nat, 1n+n, 0n, aligned)))
    case _ <> rest _ <> more:
      e = C.cancel(List.length(&2, J.Json, rest), List.length(&2, Nat, more), aligned)
      %L.score_probabilities_match_legend(rest, more, 1n+start, places, e) : {J.JText{Nat.show(start)} <> P.names_of(Q.by_level(more, 1n+start, places)) == J.JText{Nat.show(start)} <> _ : List<&2, J.Json>}
      {==}

def equal_nat(+x: Nat) -> {Nat.is_eq(x, x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      equal_nat(p)

def choose_one(+p: Nat) -> {K.choose([p]) == 0n : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+x:
      %Equal.sym(Bool, Nat.is_eq(x, x), True{}, equal_nat(x)) : {Bool.pick(Nat, _, 0n, 1n) == 0n : Nat}
      {==}

def L.only_choice_wins(name, instructions, key, description, labels, p, places):
  %Equal.sym(Nat, K.choose([p]), 0n, choose_one(p)) : {Q.pick(List.get(&2, J.Json, [J.JText{key}], _)) == J.JText{key} : J.Json}
  {==}

def L.noul_reports_yes(name, instructions, criteria, labels, yes, no, places):
  {==}

def L.success_reports_usage_and_cache(asks, rows, places, tokens, render, forward, known):
  {==}

def L.failures_preserve_status_and_message(code, message):
  {==}

def L.refusal_reasons_are_distinct(a, b, same):
  match a b:
    case K.NoQuestion{} K.NoQuestion{}:
      {==}
    case K.NoQuestion{} K.EmptyText{}:
      Empty.absurd({K.NoQuestion{} == K.EmptyText{} : K.Reason}, B.false_ne_true()(same))
    case K.NoQuestion{} K.TooLong{}:
      Empty.absurd({K.NoQuestion{} == K.TooLong{} : K.Reason}, B.false_ne_true()(same))
    case K.EmptyText{} K.NoQuestion{}:
      Empty.absurd({K.EmptyText{} == K.NoQuestion{} : K.Reason}, B.false_ne_true()(same))
    case K.EmptyText{} K.EmptyText{}:
      {==}
    case K.EmptyText{} K.TooLong{}:
      Empty.absurd({K.EmptyText{} == K.TooLong{} : K.Reason}, B.false_ne_true()(same))
    case K.TooLong{} K.NoQuestion{}:
      Empty.absurd({K.TooLong{} == K.NoQuestion{} : K.Reason}, B.false_ne_true()(same))
    case K.TooLong{} K.EmptyText{}:
      Empty.absurd({K.TooLong{} == K.EmptyText{} : K.Reason}, B.false_ne_true()(same))
    case K.TooLong{} K.TooLong{}:
      {==}
