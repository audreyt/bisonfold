# What json.bend promises: whatever is written can be read, and is the same.

import Base
import ./json.bend as J

# --- Words for the laws -------------------------------------------------------

# Half of a pair stands for no character.
def is_half(+c: U32) -> Bool:
  Bool.or(J.is_high(c), J.is_low(c))

def solid(text: String) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{Chr{c}, rest}:
      Bool.and(Bool.not(is_half(c)), solid(rest))

def is_plain(s: J.Sort) -> Bool:
  match s:
    case J.Plain{}:
      True{}
    case _:
      False{}

def all_plain(text: String) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{Chr{c}, rest}:
      Bool.and(is_plain(J.sort(c)), all_plain(rest))

def is_no_num(at: J.Num) -> Bool:
  match at:
    case J.NoNum{}:
      True{}
    case _:
      False{}

def in_text(+is_key: Bool, text: String, stack: List<&2, J.Frame>) -> J.Parse:
  J.At{J.Chars{is_key, text}, stack, J.JNull{}}

# Where a part of a JSON value may be.
type Place is Data:
  Value{}
  Items{}
  Fields{}

def number_ok(text: String) -> Bool:
  J.is_number(text, J.NStart{})

# Is this a JSON value (or the rest of a list or an object), with real numbers and whole characters?
def fine(x: J.Json, place: Place) -> Bool:
  match x place:
    case J.JNull{} Value{}:
      True{}
    case J.JTruth{_} Value{}:
      True{}
    case J.JNumber{text} Value{}:
      number_ok(text)
    case J.JText{text} Value{}:
      solid(text)
    case J.JList{items} Value{}:
      fine(items, Items{})
    case J.JObject{fields} Value{}:
      fine(fields, Fields{})
    case J.JItem{head, tail} Items{}:
      Bool.and(fine(head, Value{}), fine(tail, Items{}))
    case J.JEnd{} Items{}:
      True{}
    case J.JField{key, value, more} Fields{}:
      Bool.and(solid(key), Bool.and(fine(value, Value{}), fine(more, Fields{})))
    case J.JEnd{} Fields{}:
      True{}
    case _ _:
      False{}

# May this follow a value?
def is_after(s: J.Sort) -> Bool:
  match s:
    case J.Space{}:
      True{}
    case J.Comma{}:
      True{}
    case J.CloseList{}:
      True{}
    case J.CloseObject{}:
      True{}
    case _:
      False{}

def is_end(x: J.Json) -> Bool:
  match x:
    case J.JEnd{}:
      True{}
    case _:
      False{}

# --- One character of a text ----------------------------------------------------

law solid_text_grows:
  for +text: String
  for +c: U32
  for whole: {solid(text) == True{} : Bool}
  {J.push(text, c) == SCon{Chr{c}, text} : String}

law a_plain_character_is_read:
  for +c: U32
  for +rest: String
  for +is_key: Bool
  for +text: String
  for +stack: List<&2, J.Frame>
  for large: {U32.is_lt(c, 32) == False{} : Bool}
  for no_quote: {U32.is_eq(c, 34) == False{} : Bool}
  for no_backslash: {U32.is_eq(c, 92) == False{} : Bool}
  for whole: {solid(text) == True{} : Bool}
  {J.step(in_text(is_key, text, stack), c) == in_text(is_key, SCon{Chr{c}, text}, stack) : J.Parse}

law an_escaped_mark_is_read:
  for +c: U32
  for +is_key: Bool
  for +text: String
  for +stack: List<&2, J.Frame>
  for mark: {Bool.or(U32.is_eq(c, 34), U32.is_eq(c, 92)) == True{} : Bool}
  for whole: {solid(text) == True{} : Bool}
  {J.step(J.step(in_text(is_key, text, stack), 92), c) == in_text(is_key, SCon{Chr{c}, text}, stack) : J.Parse}

law a_digit_is_read:
  for +x: U32
  for small: {U32.is_lt(x, 16) == True{} : Bool}
  {J.digit(Char.to_u32(J.hex_digit(x))) == x : U32}

# --- Numbers --------------------------------------------------------------------

law no_number_stays_none:
  for +text: String
  {J.is_number(text, J.NoNum{}) == False{} : Bool}

law a_number_is_plain:
  for +text: String
  for +at: J.Num
  for number: {J.is_number(text, at) == True{} : Bool}
  {all_plain(text) == True{} : Bool}

law plain_text_is_kept:
  for +text: String
  for +rest: String
  for +before: String
  for +stack: List<&2, J.Frame>
  for plain: {all_plain(text) == True{} : Bool}
  {J.run(String.append(text, rest), J.At{J.Bare{before}, stack, J.JNull{}}) == J.run(rest, J.At{J.Bare{String.reverse.go(text, before)}, stack, J.JNull{}}) : J.Parse}

# --- Texts ----------------------------------------------------------------------

law a_control_character_is_read:
  for +c: U32
  for +rest: String
  for +is_key: Bool
  for +text: String
  for +stack: List<&2, J.Frame>
  for small: {U32.is_lt(c, 32) == True{} : Bool}
  for whole: {solid(text) == True{} : Bool}
  {J.run(J.quote_low(c, rest), in_text(is_key, text, stack)) == J.run(rest, in_text(is_key, SCon{Chr{c}, text}, stack)) : J.Parse}

law any_character_is_read:
  for +c: U32
  for +rest: String
  for +is_key: Bool
  for +text: String
  for +stack: List<&2, J.Frame>
  for whole: {solid(text) == True{} : Bool}
  {J.run(J.quote_one(U32.is_lt(c, 32), c, rest), in_text(is_key, text, stack)) == J.run(rest, in_text(is_key, SCon{Chr{c}, text}, stack)) : J.Parse}

law a_text_is_read:
  for +text: String
  for +rest: String
  for +is_key: Bool
  for +before: String
  for +stack: List<&2, J.Frame>
  for whole: {solid(text) == True{} : Bool}
  for whole_before: {solid(before) == True{} : Bool}
  {J.run(J.quote_all(text, rest), in_text(is_key, before, stack)) == J.run(rest, J.end_text(is_key, String.reverse.go(text, before), stack)) : J.Parse}

law turned_text_is_solid:
  for +text: String
  for +before: String
  for whole: {solid(text) == True{} : Bool}
  for whole_before: {solid(before) == True{} : Bool}
  {solid(String.reverse.go(text, before)) == True{} : Bool}

law a_text_is_finished:
  for +text: String
  for whole: {solid(text) == True{} : Bool}
  {J.finish(String.reverse.go(text, "")) == text : String}

law a_number_is_a_number:
  for +text: String
  for number: {number_ok(text) == True{} : Bool}
  {J.bare(text) == Some{J.JNumber{text}} : Maybe<&2, J.Json>}

# --- Values, lists and objects --------------------------------------------------

# A list may be empty, so after [ the reader is ready for its end too. For a value that makes no difference.
law the_first_value_is_like_any:
  for +x: J.Json
  for +rest: String
  for +stack: List<&2, J.Frame>
  for real: {fine(x, Value{}) == True{} : Bool}
  {J.run(J.write(x, rest), J.At{J.First{}, stack, J.JNull{}}) == J.run(J.write(x, rest), J.At{J.Want{}, stack, J.JNull{}}) : J.Parse}

law a_value_is_read:
  for +x: J.Json
  for +next: U32
  for +rest: String
  for +stack: List<&2, J.Frame>
  for real: {fine(x, Value{}) == True{} : Bool}
  for ends: {is_after(J.sort(next)) == True{} : Bool}
  {J.run(J.write(x, SCon{Chr{next}, rest}), J.At{J.Want{}, stack, J.JNull{}}) == J.run(rest, J.after(J.sort(next), stack, x)) : J.Parse}

law the_items_are_read:
  for +x: J.Json
  for +rest: String
  for +before: J.Json
  for +stack: List<&2, J.Frame>
  for real: {fine(x, Items{}) == True{} : Bool}
  for some: {is_end(x) == False{} : Bool}
  {J.run(J.write(x, SCon{Chr{93}, rest}), J.At{J.Want{}, J.InList{before} <> stack, J.JNull{}}) == J.run(rest, J.At{J.After{}, stack, J.JList{J.turn(before, x)}}) : J.Parse}

law the_fields_are_read:
  for +x: J.Json
  for +rest: String
  for +before: J.Json
  for +stack: List<&2, J.Frame>
  for real: {fine(x, Fields{}) == True{} : Bool}
  for some: {is_end(x) == False{} : Bool}
  {J.run(J.write(x, SCon{Chr{125}, rest}), J.At{J.WantKey{}, J.InObject{before, ""} <> stack, J.JNull{}}) == J.run(rest, J.At{J.After{}, stack, J.JObject{J.turn(before, x)}}) : J.Parse}

# --- The whole ------------------------------------------------------------------

law writing_goes_before:
  for +x: J.Json
  for +a: String
  for +b: String
  {J.write(x, String.append(a, b)) == String.append(J.write(x, a), b) : String}

law reading_goes_on:
  for +a: String
  for +b: String
  for +p: J.Parse
  {J.run(String.append(a, b), p) == J.run(b, J.run(a, p)) : J.Parse}

# Whatever is written is read again as the same value.
law what_is_written_is_read:
  for +x: J.Json
  for real: {fine(x, Value{}) == True{} : Bool}
  {J.parse(J.write(x, "")) == Some{x} : Maybe<&2, J.Json>}
