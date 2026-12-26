import Base
import ./json.bend as J
import ./wire.bend as W

# The text of a request (qev-labels-v2). It must stay as the model was trained on it.
# Laws: prompt_laws.bend

type Form is Data:
  Noul{}
  Choice{}
  Score{}

# A question: its name, the names of a choice or the levels of a score, how
# many answers it has, and its text.
type Ask is Data:
  Asked{name: String, form: Form, options: List<&2, J.Json>, count: Nat, text: String}

def system() -> String:
  "Apply the question to the state. Choose exactly one of the listed options. Respond with only its uppercase letter, with no explanation or reasoning."

# --- The labels of the answers: A to Z, then pairs that are one token --------

def not_one_token(+pair: String) -> Bool:
  String.contains(" BQ BZ CJ CQ CZ DQ DZ EJ EY FJ FQ FV FZ GJ GK GQ GZ HJ IY JF JG JH JL JN JQ ", " " ++ pair ++ " ")

def keep_unless(bad: Bool, x: String, rest: List<&2, String>) -> List<&2, String>:
  match bad:
    case True{}:
      rest
    case False{}:
      x <> rest

def with_seconds(left: Nat, +second: U32, +first: U32) -> List<&2, String>:
  match left:
    case 0n:
      Nil{}
    case 1n+more:
      +pair = {SCon{Chr{first}, SCon{Chr{second}, ""}} : String}
      keep_unless(not_one_token(pair), pair, with_seconds(more, (second + 1 : U32), first))

def pairs(left: Nat, +first: U32) -> List<&2, String>:
  match left:
    case 0n:
      Nil{}
    case 1n+more:
      List.append(&2, String, with_seconds(26n, 65, first), pairs(more, (first + 1 : U32)))

def letters(left: Nat, +c: U32) -> List<&2, String>:
  match left:
    case 0n:
      Nil{}
    case 1n+more:
      SCon{Chr{c}, ""} <> letters(more, (c + 1 : U32))

def labels() -> List<&2, String>:
  List.append(&2, String, letters(26n, 65), List.take(&2, String, pairs(26n, 65), 230n))

# --- Parts of a request -------------------------------------------------------

def get_if(same: Bool, value: J.Json, rest: J.Json) -> J.Json:
  match same:
    case True{}:
      value
    case False{}:
      rest

def get_in(fields: J.Json, +key: String) -> J.Json:
  match fields:
    case J.JField{k, value, more}:
      get_if(String.eq(k, key), value, get_in(more, key))
    case _:
      J.JNull{}

# The value of a key, or null.
def get(x: J.Json, key: String) -> J.Json:
  match x:
    case J.JObject{fields}:
      get_in(fields, key)
    case _:
      J.JNull{}

def entry(x: J.Json) -> String:
  match x:
    case J.JNull{}:
      ""
    case J.JText{text}:
      W.trim(text)
    case other:
      J.pretty(other, 0n, "")

def state_text(x: J.Json) -> String:
  match x:
    case J.JText{text}:
      text
    case other:
      J.pretty(other, 0n, "")

def or_else(+text: String, other: String) -> String:
  Bool.pick(String, String.is_empty(text), other, text)

def said(x: J.Json, other: String) -> String:
  match x:
    case J.JNull{}:
      other
    case value:
      entry(value)

# An option as it is shown: its name and what it means.
type Option is Data:
  Shown{name: String, about: String}

# --- One question ---------------------------------------------------------------

# Names and descriptions of the options.
def named(criteria: J.Json) -> List<&2, Option>:
  match criteria:
    case J.JField{name, value, more}:
      Shown{name, entry(value)} <> named(more)
    case _:
      Nil{}

def levels(criteria: J.Json, +i: Nat) -> List<&2, Option>:
  match criteria:
    case J.JItem{value, more}:
      Shown{"level " ++ Nat.show(i), entry(value)} <> levels(more, 1n+i)
    case _:
      Nil{}

def inside(x: J.Json) -> J.Json:
  match x:
    case J.JObject{fields}:
      fields
    case J.JList{items}:
      items
    case _:
      J.JEnd{}

def names_of(criteria: J.Json) -> List<&2, J.Json>:
  match criteria:
    case J.JField{name, _, more}:
      J.JText{name} <> names_of(more)
    case _:
      Nil{}

def items_of(criteria: J.Json) -> List<&2, J.Json>:
  match criteria:
    case J.JItem{value, more}:
      value <> items_of(more)
    case _:
      Nil{}

def described(+about: String) -> String:
  Bool.pick(String, String.is_empty(about), "", ": " ++ about)

def option_lines(labels: List<&2, String>, options: List<&2, Option>) -> List<&2, String>:
  match labels options:
    case Con{label, more} Con{Shown{name, about}, rest}:
      (label ++ ". " ++ name ++ described(about)) <> option_lines(more, rest)
    case _ _:
      Nil{}

def ask_text(head: String, +labels: List<&2, String>, options: List<&2, Option>, +count: Nat) -> String:
  head ++ "\n\nOptions:\n" ++ String.join(option_lines(labels, options), "\n") ++ "\n\nAnswer with one "
    ++ Bool.pick(String, Nat.is_le(count, 26n), "letter", "label") ++ ": "
    ++ String.join(List.take(&2, String, labels, count), ", ") ++ "."

def asked(+name: String, form: Form, head: String, +options: List<&2, Option>, kept: List<&2, J.Json>, +labels: List<&2, String>) -> Ask:
  +count = List.length(&2, Option, options)
  Asked{name, form, kept, count, ask_text(head, labels, options, count)}

def noul(name: String, instructions: String, +criteria: J.Json, labels: List<&2, String>) -> Ask:
  asked(name, Noul{}, "Question: " ++ or_else(instructions, "Is the statement true, or is the answer to the question yes?"),
    [Shown{"yes", said(get(criteria, "true"), "the statement is true / the answer is yes")},
      Shown{"no", said(get(criteria, "false"), "the statement is false / the answer is no")}], Nil{}, labels)

def choice(name: String, instructions: String, +criteria: J.Json, labels: List<&2, String>) -> Ask:
  asked(name, Choice{}, "Question: " ++ or_else(instructions, "Which option applies to the state?"),
    named(inside(criteria)), names_of(inside(criteria)), labels)

def score(name: String, instructions: String, +criteria: J.Json, labels: List<&2, String>) -> Ask:
  asked(name, Score{}, "Rate the state: " ++ or_else(instructions, "Which level describes the state?"),
    levels(inside(criteria), 0n), items_of(inside(criteria)), labels)

def is_type(x: J.Json, name: String) -> Bool:
  match x:
    case J.JText{text}:
      String.eq(text, name)
    case _:
      False{}

def ask_as(is_noul: Bool, is_score: Bool, name: String, +q: J.Json, labels: List<&2, String>) -> Ask:
  match is_noul is_score:
    case True{} _:
      noul(name, entry(get(q, "instructions")), get(q, "criteria"), labels)
    case False{} True{}:
      score(name, entry(get(q, "instructions")), get(q, "criteria"), labels)
    case False{} False{}:
      choice(name, entry(get(q, "instructions")), get(q, "criteria"), labels)

# The questions of a request that has no problems (protocol.bend).
def asks(fields: J.Json, +labels: List<&2, String>) -> List<&2, Ask>:
  match fields:
    case J.JField{name, +q, more}:
      ask_as(is_type(get(q, "type"), "noul"), is_type(get(q, "type"), "score"), name, q, labels) <> asks(more, labels)
    case _:
      Nil{}

# What the user turn says before the question.
def before(state: J.Json) -> String:
  "user\n<state>\n" ++ state_text(state) ++ "\n</state>\n\n"
