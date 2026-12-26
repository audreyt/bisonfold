import Base
import ./json.bend as J
import ./kernel.bend as K
import ./prompt.bend as P
import ./wire.bend as W

# What is wrong with a request, and the answers. Laws: protocol_laws.bend

type Reply is Data:
  Says{status: U32, body: J.Json}

def reason(+status: U32) -> String:
  Bool.pick(String, U32.is_eq(status, 200), "OK",
    Bool.pick(String, U32.is_eq(status, 400), "Bad Request",
      Bool.pick(String, U32.is_eq(status, 404), "Not Found",
        Bool.pick(String, U32.is_eq(status, 411), "Length Required",
          Bool.pick(String, U32.is_eq(status, 413), "Content Too Large",
            Bool.pick(String, U32.is_eq(status, 422), "Unprocessable Content",
              Bool.pick(String, U32.is_eq(status, 503), "Service Unavailable", "Internal Server Error")))))))

def response_text(+status: U32, +body: String, close: Bool) -> String:
  "HTTP/1.1 " ++ U32.show(status) ++ " " ++ reason(status) ++ "\r\nContent-Type: application/json\r\nContent-Length: "
    ++ Nat.show(W.size(body, 0n)) ++ Bool.pick(String, close, "\r\nConnection: close", "") ++ "\r\n\r\n" ++ body

def response(reply: Reply, close: Bool) -> String:
  match reply:
    case Says{status, body}:
      response_text(status, J.write(body, ""), close)

# ---------------------------------------------------------------------------
# JSON values, for short
# ---------------------------------------------------------------------------
def list(xs: List<&2, J.Json>) -> J.Json:
  match xs:
    case Nil{}:
      J.JEnd{}
    case x <> rest:
      J.JItem{x, list(rest)}

def field(name: String, value: J.Json, more: J.Json) -> J.Json:
  J.JField{name, value, more}

def text(t: String) -> J.Json:
  J.JText{t}

def failure(status: U32, message: String) -> Reply:
  Says{status, J.JObject{field("error", J.JObject{field("message", text(message), J.JEnd{})}, J.JEnd{})}}

# ---------------------------------------------------------------------------
# What is wrong with the body of /v1/systemone, in FastAPI's shape
# ---------------------------------------------------------------------------
def texts(xs: List<&2, String>) -> List<&2, J.Json>:
  match xs:
    case Nil{}:
      Nil{}
    case x <> rest:
      text(x) <> texts(rest)

def problem(place: List<&2, String>, message: String) -> J.Json:
  J.JObject{field("loc", J.JList{list(texts("body" <> place))}, field("msg", text(message), field("type", text("value_error"), J.JEnd{})))}

def problem_if(bad: Bool, place: List<&2, String>, message: String, rest: List<&2, J.Json>) -> List<&2, J.Json>:
  match bad:
    case True{}:
      problem(place, message) <> rest
    case False{}:
      rest

def length(x: J.Json, +n: Nat) -> Nat:
  match x:
    case J.JItem{_, more}:
      length(more, 1n+n)
    case J.JField{_, _, more}:
      length(more, 1n+n)
    case _:
      n

def is_object(x: J.Json) -> Bool:
  match x:
    case J.JObject{_}:
      True{}
    case _:
      False{}

def is_list(x: J.Json) -> Bool:
  match x:
    case J.JList{_}:
      True{}
    case _:
      False{}

def is_null(x: J.Json) -> Bool:
  match x:
    case J.JNull{}:
      True{}
    case _:
      False{}

def is_text(x: J.Json) -> Bool:
  match x:
    case J.JText{_}:
      True{}
    case _:
      False{}

def has(fields: J.Json, +name: String) -> Bool:
  match fields:
    case J.JField{key, _, more}:
      Bool.or(String.eq(key, name), has(more, name))
    case _:
      False{}

def repeats(fields: J.Json) -> Bool:
  match fields:
    case J.JField{key, _, +more}:
      Bool.or(has(more, key), repeats(more))
    case _:
      False{}

def fits(x: J.Json, most: Nat) -> Bool:
  +n = length(P.inside(x), 0n)
  Bool.and(Nat.is_le(1n, n), Nat.is_le(n, most))

type Wants is Data:
  Known{form: P.Form}
  Unknown{}

def wants(+said: J.Json) -> Wants:
  Bool.pick(Wants, P.is_type(said, "noul"), Known{P.Noul{}},
    Bool.pick(Wants, P.is_type(said, "choice"), Known{P.Choice{}},
      Bool.pick(Wants, P.is_type(said, "score"), Known{P.Score{}}, Unknown{})))

def question_problems(w: Wants, +name: String, +criteria: J.Json, rest: List<&2, J.Json>) -> List<&2, J.Json>:
  match w:
    case Unknown{}:
      problem(["questions", name, "type"], "type must be noul, choice, or score") <> rest
    case Known{P.Noul{}}:
      problem_if(Bool.not(Bool.or(is_null(criteria), is_object(criteria))), ["questions", name, "criteria"],
        "noul criteria must be an object", rest)
    case Known{P.Choice{}}:
      problem_if(Bool.not(Bool.and(is_object(criteria), fits(criteria, 256n))), ["questions", name, "criteria"],
        "choice criteria must be an object with 1 to 256 options",
        problem_if(repeats(P.inside(criteria)), ["questions", name, "criteria"], "the options must have different names", rest))
    case Known{P.Score{}}:
      problem_if(Bool.not(Bool.and(is_list(criteria), fits(criteria, 256n))), ["questions", name, "criteria"],
        "score criteria must be an array of 1 to 256 levels", rest)

def questions_problems(fields: J.Json) -> List<&2, J.Json>:
  match fields:
    case J.JField{name, +q, more}:
      question_problems(wants(P.get(q, "type")), name, P.get(q, "criteria"), questions_problems(more))
    case _:
      Nil{}

def body_problems(ok: Bool, +questions: J.Json) -> List<&2, J.Json>:
  match ok:
    case False{}:
      [problem(["questions"], "questions must be an object with 1 to 64 entries")]
    case True{}:
      problem_if(repeats(P.inside(questions)), ["questions"], "the questions must have different names",
        questions_problems(P.inside(questions)))

def problems_in(ok: Bool, +body: J.Json) -> List<&2, J.Json>:
  match ok:
    case False{}:
      [problem([], "body must be a JSON object")]
    case True{}:
      +state = P.get(body, "state")
      +questions = P.get(body, "questions")
      problem_if(Bool.not(Bool.or(is_text(state), Bool.or(is_object(state), is_list(state)))), ["state"],
        "state must be a string, object, or array",
        body_problems(Bool.and(is_object(questions), fits(questions, 64n)), questions))

def problems(+body: J.Json) -> List<&2, J.Json>:
  problems_in(is_object(body), body)

# ---------------------------------------------------------------------------
# Answers. Probabilities are whole millionths, as in the kernel.
# ---------------------------------------------------------------------------
def tens(n: Nat) -> Nat:
  match n:
    case 0n:
      1n
    case 1n+p:
      Nat.mul(10n, tens(p))

def digit(d: Nat) -> Char:
  Chr{U32.from_nat(Nat.add(48n, d))}

# The digits after the point of x / tens(places), without zeros at the end.
def fraction(places: Nat, +x: Nat) -> String:
  match places x:
    case 0n _:
      ""
    case 1n+_ 0n:
      ""
    case 1n+ +p 1n+ +y:
      SCon{digit(Nat.div(1n+y, tens(p))), fraction(p, Nat.mod(1n+y, tens(p)))}

def or_zero(text: String) -> String:
  match text:
    case SNil{}:
      "0"
    case SCon{c, rest}:
      SCon{c, rest}

# x / tens(places) as a decimal: 1.0, 0.25
def decimal(+places: Nat, +x: Nat) -> J.Json:
  J.JNumber{Nat.show(Nat.div(x, tens(places))) ++ "." ++ or_zero(fraction(places, Nat.mod(x, tens(places))))}

def by_name(names: List<&2, J.Json>, ps: List<&2, Nat>, +places: Nat) -> J.Json:
  match names ps:
    case Con{J.JText{name}, more} Con{p, rest}:
      field(name, decimal(places, p), by_name(more, rest, places))
    case _ _:
      J.JEnd{}

def by_level(ps: List<&2, Nat>, +i: Nat, +places: Nat) -> J.Json:
  match ps:
    case p <> rest:
      field(Nat.show(i), decimal(places, p), by_level(rest, 1n+i, places))
    case Nil{}:
      J.JEnd{}

def legend(levels: List<&2, J.Json>, +i: Nat) -> J.Json:
  match levels:
    case level <> rest:
      field(Nat.show(i), level, legend(rest, 1n+i))
    case Nil{}:
      J.JEnd{}

def pick(options: Maybe<&2, J.Json>) -> J.Json:
  match options:
    case Some{x}:
      x
    case None{}:
      J.JNull{}

def confidence(+one: Nat, +ps: List<&2, Nat>) -> Nat:
  Bool.pick(Nat, Nat.is_le(K.count(ps), 1n), one, K.sure(one, ps))

def answer_as(form: P.Form, +options: List<&2, J.Json>, +ps: List<&2, Nat>, +places: Nat) -> J.Json:
  match form:
    case P.Noul{}:
      field("type", text("noul"), field("noul", decimal(places, K.at(ps, 0n)), J.JEnd{}))
    case P.Choice{}:
      field("type", text("choice"), field("choice", pick(List.get(&2, J.Json, options, K.choose(ps))),
        field("probabilities", J.JObject{by_name(options, ps, places)}, field("confidence", decimal(places, confidence(tens(places), ps)), J.JEnd{}))))
    case P.Score{}:
      field("type", text("score"), field("score", decimal(places, K.rate(ps)), field("legend", J.JObject{legend(options, 0n)},
        field("probabilities", J.JObject{by_level(ps, 0n, places)}, field("confidence", decimal(places, K.settled(tens(places), ps)), J.JEnd{})))))

def answer(ask: P.Ask, ps: List<&2, Nat>, places: Nat) -> J.Json:
  match ask:
    case P.Asked{_, form, options, _, _}:
      J.JObject{answer_as(form, options, ps, places)}

def name_of(ask: P.Ask) -> String:
  match ask:
    case P.Asked{name, _, _, _, _}:
      name

def next_row(rows: List<&2, List<&2, Nat>>) -> List<&2, Nat>:
  match rows:
    case Nil{}:
      Nil{}
    case row <> _:
      row

# One answer for each question, in the order of the questions, each from its own row of probabilities.
def answers(asks: List<&2, P.Ask>, +rows: List<&2, List<&2, Nat>>, +places: Nat) -> J.Json:
  match asks:
    case Nil{}:
      J.JEnd{}
    case +ask <> rest:
      field(name_of(ask), answer(ask, next_row(rows), places), answers(rest, List.tail(&2, List<&2, Nat>, rows), places))

def model() -> String:
  "baselabs/bison-1"

def whole(n: Nat) -> J.Json:
  J.JNumber{Nat.show(n)}

# Microseconds as milliseconds.
def millis(micros: Nat) -> J.Json:
  decimal(3n, micros)

def report(asks: List<&2, P.Ask>, rows: List<&2, List<&2, Nat>>, places: Nat, tokens: Nat, render: Nat, forward: Nat, known: Bool, images: Nat) -> Reply:
  Says{200, J.JObject{field("model", text(model()), field("answers", J.JObject{answers(asks, rows, places)},
    field("usage", J.JObject{field("input_tokens", whole(tokens), field("output_tokens", whole(0n), field("image_count", whole(images), J.JEnd{})))},
      field("timing", J.JObject{field("render_ms", millis(render), field("forward_ms", millis(forward),
        field("state_cached", J.JTruth{known}, J.JEnd{})))}, J.JEnd{}))))}}

def answered(asks: List<&2, P.Ask>, rows: List<&2, List<&2, Nat>>, places: Nat, tokens: Nat, render: Nat, forward: Nat, known: Bool) -> Reply:
  report(asks, rows, places, tokens, render, forward, known, 0n)

def health() -> Reply:
  Says{200, J.JObject{field("status", text("ok"), J.JEnd{})}}

def models(most: Nat) -> Reply:
  Says{200, J.JObject{field("object", text("list"),
    field("data", J.JList{list([J.JObject{field("id", text(model()), field("object", text("model"), field("max_model_len", whole(most),
      field("input_modalities", J.JList{list([text("text"), text("image")])}, J.JEnd{}))))}])},
      field("models", J.JList{list([J.JObject{field("name", text(model()), field("description", text("bison-1 4-bit, Bend + MLX"),
        field("release_date", text(""), J.JEnd{})))}])}, J.JEnd{})))}}

def refusal(why: K.Reason) -> String:
  match why:
    case K.NoQuestion{}:
      "there is no question"
    case K.EmptyText{}:
      "the state or a question has no tokens"
    case K.TooLong{}:
      "the request is too long"
