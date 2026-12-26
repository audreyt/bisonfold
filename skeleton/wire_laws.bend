# What wire.bend promises about bytes and text.
#
# NOT promised here: that the system hands over the bytes that were sent.

import Base
import ./wire.bend as W

# --- Words for the laws -------------------------------------------------------

# All bytes that a flow holds, in the order in which they came.
def bytes_of(flow: W.Flow) -> List<&2, U32>:
  match flow:
    case W.InHead{_, read}:
      List.reverse(&2, U32, read)
    case W.InBody{_, read}:
      List.reverse(&2, U32, read)
    case W.Whole{read, rest}:
      List.append(&2, U32, List.reverse(&2, U32, read), rest)
    case W.Cut{}:
      Nil{}

# How long the part is, when it is whole.
def part_length(flow: W.Flow) -> Nat:
  match flow:
    case W.InHead{_, read}:
      List.length(&2, U32, read)
    case W.InBody{left, read}:
      Nat.add(left, List.length(&2, U32, read))
    case W.Whole{read, _}:
      List.length(&2, U32, read)
    case W.Cut{}:
      0n

# UTF-8 as RFC 3629 defines it.
def utf8_as(one: Bool, two: Bool, three: Bool, +c: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match one two three:
    case True{} _ _:
      c <> rest
    case False{} True{} _:
      (192 + c / 64 : U32) <> (128 + c % 64 : U32) <> rest
    case False{} False{} True{}:
      (224 + c / 4096 : U32) <> (128 + (c / 64) % 64 : U32) <> (128 + c % 64 : U32) <> rest
    case False{} False{} False{}:
      (240 + c / 262144 : U32) <> (128 + (c / 4096) % 64 : U32) <> (128 + (c / 64) % 64 : U32) <> (128 + c % 64 : U32) <> rest

def utf8_one(+c: U32, rest: List<&2, U32>) -> List<&2, U32>:
  utf8_as(U32.is_lt(c, 128), U32.is_lt(c, 2048), U32.is_lt(c, 65536), c, rest)

def utf8(text: String) -> List<&2, U32>:
  match text:
    case SNil{}:
      Nil{}
    case SCon{Chr{c}, rest}:
      utf8_one(c, utf8(rest))

# Is each character one that Unicode has? Halves of pairs are none.
def is_unicode(+c: U32) -> Bool:
  Bool.and(U32.is_lt(c, 1114112), Bool.or(U32.is_lt(c, 55296), U32.is_ge(c, 57344)))

def all_unicode(text: String) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{Chr{c}, rest}:
      Bool.and(is_unicode(c), all_unicode(rest))

# What reading gives after these characters, the last of them first.
def read_so_far(text: String) -> W.Text:
  W.Reading{0n, 0, 0, text}

# How much of \\r\\n\\r\\n is still to come after these bytes, the last of them first.
def left_of(read: List<&2, U32>) -> Nat:
  match read:
    case Nil{}:
      4n
    case +a <> Nil{}:
      Bool.pick(Nat, U32.is_eq(a, 13), 3n, 4n)
    case +a <> +b <> Nil{}:
      Bool.pick(Nat, U32.is_eq(a, 13), 3n, Bool.pick(Nat, Bool.and(U32.is_eq(a, 10), U32.is_eq(b, 13)), 2n, 4n))
    case +a <> +b <> +c <> Nil{}:
      Bool.pick(Nat, U32.is_eq(a, 13), Bool.pick(Nat, Bool.and(U32.is_eq(b, 10), U32.is_eq(c, 13)), 1n, 3n),
        Bool.pick(Nat, Bool.and(U32.is_eq(a, 10), U32.is_eq(b, 13)), 2n, 4n))
    case +a <> +b <> +c <> +d <> _:
      Bool.pick(Nat, U32.is_eq(a, 13), Bool.pick(Nat, Bool.and(U32.is_eq(b, 10), U32.is_eq(c, 13)), 1n, 3n),
        Bool.pick(Nat, Bool.and(U32.is_eq(a, 10), U32.is_eq(b, 13)), Bool.pick(Nat, Bool.and(U32.is_eq(c, 10), U32.is_eq(d, 13)), 0n, 2n), 4n))

def no_end(read: List<&2, U32>) -> Bool:
  match read:
    case Nil{}:
      True{}
    case +a <> +rest:
      Bool.and(Nat.is_lt(0n, left_of(a <> rest)), no_end(rest))

def no_end_before(read: List<&2, U32>) -> Bool:
  match read:
    case Nil{}:
      True{}
    case _ <> rest:
      no_end(rest)

# A head that goes on has not ended yet, and one that is whole has just ended.
def ends_right(flow: W.Flow) -> Bool:
  match flow:
    case W.InHead{left, +read}:
      Bool.and(Nat.is_eq(left, left_of(read)), no_end(read))
    case W.Whole{Nil{}, _}:
      False{}
    case W.Whole{+a <> +read, _}:
      Bool.and(Nat.is_eq(left_of(a <> read), 0n), no_end(read))
    case _:
      False{}

def reads(order: W.Order, +length: Nat) -> Bool:
  match order:
    case W.Read{n}:
      Nat.is_eq(n, length)
    case _:
      False{}

def is_ask(route: W.Route) -> Bool:
  match route:
    case W.Ask{}:
      True{}
    case _:
      False{}

def is_some(x: Maybe<&2, Nat>, +n: Nat) -> Bool:
  match x:
    case Some{m}:
      Nat.is_eq(m, n)
    case None{}:
      False{}

# --- A request is the same however the network cuts it ------------------------

law reverse_is_append:
  for +xs: List<&2, U32>
  for +ys: List<&2, U32>
  for +zs: List<&2, U32>
  {List.append(&2, U32, List.reverse.go(&2, U32, xs, ys), zs) == List.reverse.go(&2, U32, xs, List.append(&2, U32, ys, zs)) : List<&2, U32>}

# Nothing is lost, added or moved.
law body_keeps_all_bytes:
  for +bytes: List<&2, U32>
  for +left: Nat
  for +read: List<&2, U32>
  {bytes_of(W.in_body(bytes, left, read)) == List.reverse.go(&2, U32, read, bytes) : List<&2, U32>}

law head_keeps_all_bytes:
  for +bytes: List<&2, U32>
  for +left: Nat
  for +read: List<&2, U32>
  {bytes_of(W.in_head(bytes, left, read)) == List.reverse.go(&2, U32, read, bytes) : List<&2, U32>}

# The body is exactly as long as the head says.
law body_has_its_length:
  for +bytes: List<&2, U32>
  for +left: Nat
  for +read: List<&2, U32>
  {part_length(W.in_body(bytes, left, read)) == Nat.add(left, List.length(&2, U32, read)) : Nat}

# Two packets, or one: it makes no difference.
law packets_do_not_matter_to_the_body:
  for +one: List<&2, U32>
  for +two: List<&2, U32>
  for +left: Nat
  for +read: List<&2, U32>
  {W.in_body(List.append(&2, U32, one, two), left, read) == W.flow_on(W.in_body(one, left, read), two) : W.Flow}

law packets_do_not_matter_to_the_head:
  for +one: List<&2, U32>
  for +two: List<&2, U32>
  for +left: Nat
  for +read: List<&2, U32>
  {W.in_head(List.append(&2, U32, one, two), left, read) == W.flow_on(W.in_head(one, left, read), two) : W.Flow}

# --- Text ---------------------------------------------------------------------

law one_byte_is_read:
  for +c: U32
  for +text: String
  for small: {U32.is_lt(c, 128) == True{} : Bool}
  {W.byte(read_so_far(text), c) == read_so_far(SCon{Chr{c}, text}) : W.Text}

law two_bytes_are_read:
  for +c: U32
  for +text: String
  for large: {U32.is_lt(c, 128) == False{} : Bool}
  for small: {U32.is_lt(c, 2048) == True{} : Bool}
  {W.byte(W.byte(read_so_far(text), (192 + c / 64 : U32)), (128 + c % 64 : U32)) == read_so_far(SCon{Chr{c}, text}) : W.Text}

law three_bytes_are_read:
  for +c: U32
  for +text: String
  for large: {U32.is_lt(c, 2048) == False{} : Bool}
  for small: {U32.is_lt(c, 65536) == True{} : Bool}
  for unicode: {is_unicode(c) == True{} : Bool}
  {W.byte(W.byte(W.byte(read_so_far(text), (224 + c / 4096 : U32)), (128 + (c / 64) % 64 : U32)), (128 + c % 64 : U32)) == read_so_far(SCon{Chr{c}, text}) : W.Text}

law four_bytes_are_read:
  for +c: U32
  for +text: String
  for large: {U32.is_lt(c, 65536) == False{} : Bool}
  for unicode: {is_unicode(c) == True{} : Bool}
  {W.byte(W.byte(W.byte(W.byte(read_so_far(text), (240 + c / 262144 : U32)), (128 + (c / 4096) % 64 : U32)), (128 + (c / 64) % 64 : U32)), (128 + c % 64 : U32)) == read_so_far(SCon{Chr{c}, text}) : W.Text}

law text_is_read_after_any_other:
  for +text: String
  for +before: String
  for unicode: {all_unicode(text) == True{} : Bool}
  {W.read_text(utf8(text), read_so_far(before)) == read_so_far(String.reverse.go(text, before)) : W.Text}

law text_reversed_twice:
  for +a: String
  for +b: String
  for +c: String
  {String.reverse.go(String.reverse.go(a, b), c) == String.reverse.go(b, String.append(a, c)) : String}

law text_and_nothing:
  for +a: String
  {String.append(a, "") == a : String}

# Every text comes back from its bytes.
law text_comes_back:
  for +text: String
  for unicode: {all_unicode(text) == True{} : Bool}
  {W.text_of(utf8(text)) == Some{text} : Maybe<&2, String>}

# Content-Length is the number of bytes.
law size_counts_bytes:
  for +text: String
  for +n: Nat
  {W.size(text, n) == Nat.add(List.length(&2, U32, utf8(text)), n) : Nat}

# --- A head ends where HTTP says ----------------------------------------------

law the_count_is_exact:
  for +read: List<&2, U32>
  for +b: U32
  for going: {Nat.is_lt(0n, left_of(read)) == True{} : Bool}
  {W.left_after(left_of(read), b) == left_of(b <> read) : Nat}

law the_head_ends_at_the_first_blank_line_from:
  for +bytes: List<&2, U32>
  for +left: Nat
  for +read: List<&2, U32>
  for count: {left == left_of(read) : Nat}
  for not_yet: {no_end_before(read) == True{} : Bool}
  {ends_right(W.in_head(bytes, left, read)) == True{} : Bool}

law the_head_ends_at_the_first_blank_line:
  for +bytes: List<&2, U32>
  {ends_right(W.in_head(bytes, 4n, Nil{})) == True{} : Bool}

# --- Only a proper request gets to the model ----------------------------------

law only_asking_reads:
  for +route: W.Route
  for +length: Maybe<&2, Nat>
  for +chunked: Bool
  for +limit: Nat
  for +n: Nat
  for read: {reads(W.order_for(route, length, chunked, limit), n) == True{} : Bool}
  {Bool.and(Bool.and(is_ask(route), Bool.not(chunked)), Bool.and(is_some(length, n), Nat.is_le(n, limit))) == True{} : Bool}

law asking_is_a_post_to_one_path:
  for +method: String
  for +path: String
  for ask: {is_ask(W.route(method, path)) == True{} : Bool}
  {Bool.and(String.eq(method, "POST"), String.eq(path, "/v1/systemone")) == True{} : Bool}

# --- Trimming takes blanks, and nothing else ----------------------------------

def last_is_blank(text: String) -> Bool:
  W.first_is_blank(String.reverse(text))

law no_blank_at_the_start:
  for +fuel: Nat
  for +text: String
  for enough: {Nat.is_le(String.length(text), fuel) == True{} : Bool}
  {W.first_is_blank(W.trim_left(fuel, W.first_is_blank(text), text)) == False{} : Bool}

law nothing_to_trim_at_the_start:
  for +fuel: Nat
  for +text: String
  for solid: {W.first_is_blank(text) == False{} : Bool}
  {W.trim_left(fuel, W.first_is_blank(text), text) == text : String}

law no_blank_at_the_end:
  for +text: String
  {last_is_blank(W.trim(text)) == False{} : Bool}

law solid_text_is_kept:
  for +text: String
  for start: {W.first_is_blank(text) == False{} : Bool}
  for end: {last_is_blank(text) == False{} : Bool}
  {W.trim(text) == text : String}
