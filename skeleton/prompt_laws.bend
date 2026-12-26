# The text boundary of the prompt. These laws stop before Words.encode:
# in particular they do not assume that a given string has a particular token ID.
import Base
import ./json.bend as J
import ./prompt.bend as P

# Recover by character offset, not by searching for a closing tag. Even a
# state containing the delimiters or the spelling of a control token is data.
def payload(state: String, question: String) -> String:
  String.drop(P.before(J.JText{state}) ++ question, String.length("user\n<state>\n"))

law state_is_verbatim:
  for +state: String
  for +question: String
  {String.take(payload(state, question), String.length(state)) == state : String}

law question_starts_after_state:
  for +state: String
  for +question: String
  {String.drop(payload(state, question), String.length(state)) == "\n</state>\n\n" ++ question : String}

# Concatenate two runs of fields. A non-field ends a run, as in P.asks.
def followed_by(fields: J.Json, after: J.Json) -> J.Json:
  match fields:
    case J.JField{k, v, rest}:
      J.JField{k, v, followed_by(rest, after)}
    case _:
      after

def names(asks: List<&2, P.Ask>) -> List<&2, J.Json>:
  match asks:
    case Nil{}:
      Nil{}
    case P.Asked{name, _, _, _, _} <> rest:
      J.JText{name} <> names(rest)

law question_order:
  for +fields: J.Json
  for +labels: List<&2, String>
  {names(P.asks(fields, labels)) == P.names_of(fields) : List<&2, J.Json>}

# Equality of entire Asks includes text, tag, saved options and slot count.
law independent_batches:
  for +left: J.Json
  for +right: J.Json
  for +labels: List<&2, String>
  {P.asks(followed_by(left, right), labels) == List.append(&2, P.Ask, P.asks(left, labels), P.asks(right, labels)) : List<&2, P.Ask>}

law as_if_asked_alone:
  for +before: J.Json
  for +name: String
  for +q: J.Json
  for +after: J.Json
  for +labels: List<&2, String>
  {List.get(&2, P.Ask, P.asks(followed_by(before, J.JField{name, q, after}), labels), List.length(&2, J.Json, P.names_of(before))) == List.head(&2, P.Ask, P.asks(J.JField{name, q, J.JEnd{}}, labels)) : Maybe<&2, P.Ask>}

type Slots is Data:
  SlotsFor{form: P.Form, options: List<&2, J.Json>, count: Nat}

def slots(ask: P.Ask) -> Slots:
  match ask:
    case P.Asked{_, form, options, count, _}:
      SlotsFor{form, options, count}

# Slot counts come from displayed options. The independently collected keys
# and level values used to construct the response must agree with them.
def expected(noul: Bool, score: Bool, +criteria: J.Json) -> Slots:
  match noul score:
    case True{} _:
      SlotsFor{P.Noul{}, Nil{}, 2n}
    case False{} True{}:
      +xs = P.items_of(P.inside(criteria))
      SlotsFor{P.Score{}, xs, List.length(&2, J.Json, xs)}
    case False{} False{}:
      +xs = P.names_of(P.inside(criteria))
      SlotsFor{P.Choice{}, xs, List.length(&2, J.Json, xs)}

law slots_match_answers:
  for +noul: Bool
  for +score: Bool
  for +name: String
  for +q: J.Json
  for +labels: List<&2, String>
  {slots(P.ask_as(noul, score, name, q, labels)) == expected(noul, score, P.get(q, "criteria")) : Slots}

# Cardinality of the lines and the answer suffix, including short label lists.
law one_line_per_label:
  for +labels: List<&2, String>
  for +options: List<&2, P.Option>
  {List.length(&2, String, P.option_lines(labels, options)) == List.length(&2, String, List.take(&2, String, labels, List.length(&2, P.Option, options))) : Nat}

law enough_labels_show_all_options:
  for +labels: List<&2, String>
  for +options: List<&2, P.Option>
  for enough: {Nat.is_le(List.length(&2, P.Option, options), List.length(&2, String, labels)) == True{} : Bool}
  {List.length(&2, String, P.option_lines(labels, options)) == List.length(&2, P.Option, options) : Nat}

# Every two-character candidate survives the exclusion table or is absent.
# This is a guarantee about the table, not about a foreign tokenizer.
def checked(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case +x <> rest:
      Bool.and(Nat.is_eq(String.length(x), 2n), Bool.and(Bool.not(P.not_one_token(x)), checked(rest)))

law pair_labels_are_checked:
  for +left: Nat
  for +first: U32
  {checked(P.pairs(left, first)) == True{} : Bool}
