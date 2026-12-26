# Pure request validation and JSON responses. The HTTP dispatch that turns
# a nonempty problem list into status 422 lives in main.bend, outside this proof.
import Base
import ./json.bend as J
import ./kernel.bend as K
import ./prompt.bend as P
import ./prompt_laws.bend as A
import ./protocol.bend as Q

# --- Acceptance, independent of the error list and its construction ----------

def size(x: J.Json) -> Nat:
  match x:
    case J.JField{_, _, more}:
      1n+size(more)
    case J.JItem{_, more}:
      1n+size(more)
    case _:
      0n

def in_range(+n: Nat, limit: Nat) -> Bool:
  Bool.and(Nat.is_le(1n, n), Nat.is_le(n, limit))

def state_ok(state: J.Json) -> Bool:
  match state:
    case J.JText{_}:
      True{}
    case J.JList{_}:
      True{}
    case J.JObject{_}:
      True{}
    case _:
      False{}

def noul_ok(x: J.Json) -> Bool:
  match x:
    case J.JNull{}:
      True{}
    case J.JObject{_}:
      True{}
    case _:
      False{}

def choice_ok(x: J.Json) -> Bool:
  match x:
    case J.JObject{+fields}:
      Bool.and(in_range(size(fields), 256n), Bool.not(Q.repeats(fields)))
    case _:
      False{}

def score_ok(x: J.Json) -> Bool:
  match x:
    case J.JList{items}:
      in_range(size(items), 256n)
    case _:
      False{}

def allowed(noul: Bool, choice: Bool, score: Bool, x: J.Json) -> Bool:
  match noul choice score:
    case True{} _ _:
      noul_ok(x)
    case False{} True{} _:
      choice_ok(x)
    case False{} False{} True{}:
      score_ok(x)
    case False{} False{} False{}:
      False{}

def question_ok(+said: J.Json, criteria: J.Json) -> Bool:
  allowed(P.is_type(said, "noul"), P.is_type(said, "choice"), P.is_type(said, "score"), criteria)

def all_ok(fields: J.Json) -> Bool:
  match fields:
    case J.JField{_, +q, more}:
      Bool.and(question_ok(P.get(q, "type"), P.get(q, "criteria")), all_ok(more))
    case _:
      True{}

def questions_ok(x: J.Json) -> Bool:
  match x:
    case J.JObject{+fields}:
      Bool.and(in_range(size(fields), 64n), Bool.and(Bool.not(Q.repeats(fields)), all_ok(fields)))
    case _:
      False{}

def valid(x: J.Json) -> Bool:
  match x:
    case J.JObject{+fields}:
      Bool.and(state_ok(P.get_in(fields, "state")), questions_ok(P.get_in(fields, "questions")))
    case _:
      False{}

def clean(errors: List<&2, J.Json>) -> Bool:
  List.is_empty(&2, J.Json, errors)

law validation_is_exact:
  for +body: J.Json
  {clean(Q.problems(body)) == valid(body) : Bool}

# Nonadjacent duplicates, even with arbitrary fields on either side.
def twice(left: J.Json, +key: String, x: J.Json, middle: J.Json, y: J.Json, right: J.Json) -> J.Json:
  A.followed_by(left, J.JField{key, x, A.followed_by(middle, J.JField{key, y, right})})

law duplicate_names_are_detected:
  for +left: J.Json
  for +key: String
  for +x: J.Json
  for +middle: J.Json
  for +y: J.Json
  for +right: J.Json
  {Q.repeats(twice(left, key, x, middle, y, right)) == True{} : Bool}

law repeated_questions_are_rejected:
  for +state: J.Json
  for +fields: J.Json
  for repeated: {Q.repeats(fields) == True{} : Bool}
  {clean(Q.problems(J.JObject{J.JField{"state", state, J.JField{"questions", J.JObject{fields}, J.JEnd{}}}})) == False{} : Bool}

# Per-question errors accumulate in order; no failure masks a later one.
law all_question_errors_survive:
  for +left: J.Json
  for +right: J.Json
  {Q.questions_problems(A.followed_by(left, right)) == List.append(&2, J.Json, Q.questions_problems(left), Q.questions_problems(right)) : List<&2, J.Json>}

law unknown_type_location:
  for +name: String
  for +q: J.Json
  for +tail: J.Json
  for unknown: {Q.wants(P.get(q, "type")) == Q.Unknown{} : Q.Wants}
  {Q.questions_problems(J.JField{name, q, tail}) == Q.problem(["questions", name, "type"], "type must be noul, choice, or score") <> Q.questions_problems(tail) : List<&2, J.Json>}

law problem_path_round_trip:
  for +path: List<&2, String>
  for +message: String
  {P.items_of(P.inside(P.get(Q.problem(path, message), "loc"))) == J.JText{"body"} <> Q.texts(path) : List<&2, J.Json>}

# --- Answer order and independence -------------------------------------------

law answer_names_follow_request:
  for +fields: J.Json
  for +labels: List<&2, String>
  for +rows: List<&2, List<&2, Nat>>
  for +places: Nat
  {P.names_of(Q.answers(P.asks(fields, labels), rows, places)) == P.names_of(fields) : List<&2, J.Json>}

# Even short or surplus row lists cannot change the number of answers.
law one_answer_per_question:
  for +fields: J.Json
  for +labels: List<&2, String>
  for +rows: List<&2, List<&2, Nat>>
  for +places: Nat
  {Q.length(Q.answers(P.asks(fields, labels), rows, places), 0n) == List.length(&2, J.Json, P.names_of(fields)) : Nat}

def field_at(fields: J.Json, index: Nat) -> J.Json:
  match fields index:
    case J.JField{k, v, _} 0n:
      J.JField{k, v, J.JEnd{}}
    case J.JField{_, _, rest} 1n+i:
      field_at(rest, i)
    case _ _:
      J.JEnd{}

law same_answer_as_alone:
  for +before: List<&2, P.Ask>
  for +earlier: List<&2, List<&2, Nat>>
  for +ask: P.Ask
  for +row: List<&2, Nat>
  for +after: List<&2, P.Ask>
  for +later: List<&2, List<&2, Nat>>
  for +places: Nat
  for aligned: {List.length(&2, P.Ask, before) == List.length(&2, List<&2, Nat>, earlier) : Nat}
  {field_at(Q.answers(List.append(&2, P.Ask, before, ask <> after), List.append(&2, List<&2, Nat>, earlier, row <> later), places), List.length(&2, P.Ask, before)) == Q.answers([ask], [row], places) : J.Json}

# --- What each answer contains ----------------------------------------------

def values(fields: J.Json) -> List<&2, J.Json>:
  match fields:
    case J.JField{_, v, rest}:
      v <> values(rest)
    case _:
      Nil{}

def decimals(ps: List<&2, Nat>, +places: Nat) -> List<&2, J.Json>:
  match ps:
    case Nil{}:
      Nil{}
    case p <> rest:
      Q.decimal(places, p) <> decimals(rest, places)

law choice_probability_keys:
  for +names: List<&2, String>
  for +ps: List<&2, Nat>
  for +places: Nat
  {P.names_of(Q.by_name(Q.texts(names), ps, places)) == Q.texts(List.take(&2, String, names, List.length(&2, Nat, ps))) : List<&2, J.Json>}

law choice_probability_values:
  for +names: List<&2, String>
  for +ps: List<&2, Nat>
  for +places: Nat
  {values(Q.by_name(Q.texts(names), ps, places)) == decimals(List.take(&2, Nat, ps, List.length(&2, String, names)), places) : List<&2, J.Json>}

law score_legend_preserves_levels:
  for +levels: List<&2, J.Json>
  for +start: Nat
  {values(Q.legend(levels, start)) == levels : List<&2, J.Json>}

law score_probabilities_match_legend:
  for +levels: List<&2, J.Json>
  for +ps: List<&2, Nat>
  for +start: Nat
  for +places: Nat
  for aligned: {List.length(&2, J.Json, levels) == List.length(&2, Nat, ps) : Nat}
  {P.names_of(Q.by_level(ps, start, places)) == P.names_of(Q.legend(levels, start)) : List<&2, J.Json>}

law only_choice_wins:
  for +name: String
  for +instructions: String
  for +key: String
  for +description: J.Json
  for +labels: List<&2, String>
  for +p: Nat
  for +places: Nat
  {P.get(Q.answer(P.choice(name, instructions, J.JObject{J.JField{key, description, J.JEnd{}}}, labels), [p], places), "choice") == J.JText{key} : J.Json}

law noul_reports_yes:
  for +name: String
  for +instructions: String
  for +criteria: J.Json
  for +labels: List<&2, String>
  for +yes: Nat
  for +no: Nat
  for +places: Nat
  {P.get(Q.answer(P.noul(name, instructions, criteria, labels), [yes, no], places), "noul") == Q.decimal(places, yes) : J.Json}

# --- Observable metadata, including failures --------------------------------

def status(r: Q.Reply) -> U32:
  match r:
    case Q.Says{code, _}:
      code

def body_of(r: Q.Reply) -> J.Json:
  match r:
    case Q.Says{_, body}:
      body

type Report is Data:
  Reported{code: U32, answers: J.Json, input: J.Json, output: J.Json, cached: J.Json}

def report(+r: Q.Reply) -> Report:
  +body = body_of(r)
  +usage = P.get(body, "usage")
  Reported{status(r), P.get(body, "answers"), P.get(usage, "input_tokens"), P.get(usage, "output_tokens"), P.get(P.get(body, "timing"), "state_cached")}

law success_reports_usage_and_cache:
  for +asks: List<&2, P.Ask>
  for +rows: List<&2, List<&2, Nat>>
  for +places: Nat
  for +tokens: Nat
  for +render: Nat
  for +forward: Nat
  for +known: Bool
  {report(Q.answered(asks, rows, places, tokens, render, forward, known)) == Reported{200, J.JObject{Q.answers(asks, rows, places)}, J.JNumber{Nat.show(tokens)}, J.JNumber{"0"}, J.JTruth{known}} : Report}

law failures_preserve_status_and_message:
  for +code: U32
  for +message: String
  {(status(Q.failure(code, message)), P.get(P.get(body_of(Q.failure(code, message)), "error"), "message")) == (code, J.JText{message}) : U32 & J.Json}

law refusal_reasons_are_distinct:
  for +a: K.Reason
  for +b: K.Reason
  for same: {String.eq(Q.refusal(a), Q.refusal(b)) == True{} : Bool}
  {a == b : K.Reason}
