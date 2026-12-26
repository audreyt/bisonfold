import Base

# Bytes and text: UTF-8, and HTTP on the way in. Laws: wire_laws.bend

# ---------------------------------------------------------------------------
# UTF-8. Bytes that are not UTF-8 give no text.
# ---------------------------------------------------------------------------
type Text is Data:
  Reading{more: Nat, code: U32, least: U32, text: String}
  NotText{}

def lead(+b: U32, +text: String) -> Text:
  Bool.pick(Text, U32.is_lt(b, 128), Reading{0n, 0, 0, SCon{Chr{b}, text}},
    Bool.pick(Text, U32.is_lt(b, 194), NotText{},
      Bool.pick(Text, U32.is_lt(b, 224), Reading{1n, (b - 192 : U32), 128, text},
        Bool.pick(Text, U32.is_lt(b, 240), Reading{2n, (b - 224 : U32), 2048, text},
          Bool.pick(Text, U32.is_lt(b, 245), Reading{3n, (b - 240 : U32), 65536, text}, NotText{})))))

def is_scalar(+c: U32, least: U32) -> Bool:
  Bool.and(U32.is_ge(c, least), Bool.and(U32.is_lt(c, 1114112), Bool.or(U32.is_lt(c, 55296), U32.is_ge(c, 57344))))

def last_byte(ok: Bool, c: U32, text: String) -> Text:
  match ok:
    case True{}:
      Reading{0n, 0, 0, SCon{Chr{c}, text}}
    case False{}:
      NotText{}

def follow(ok: Bool, more: Nat, +code: U32, least: U32, text: String) -> Text:
  match ok more:
    case True{} 0n:
      last_byte(is_scalar(code, least), code, text)
    case True{} 1n+left:
      Reading{1n+left, code, least, text}
    case False{} _:
      NotText{}

def byte(t: Text, +b: U32) -> Text:
  match t:
    case Reading{0n, _, _, text}:
      lead(b, text)
    case Reading{1n+more, code, least, text}:
      follow(Bool.and(U32.is_ge(b, 128), U32.is_lt(b, 192)), more, (code * 64 + (b - 128) : U32), least, text)
    case NotText{}:
      NotText{}

def read_text(bytes: List<&2, U32>, t: Text) -> Text:
  match bytes:
    case Nil{}:
      t
    case b <> rest:
      read_text(rest, byte(t, b))

def text_end(t: Text) -> Maybe<&2, String>:
  match t:
    case Reading{0n, _, _, text}:
      Some{String.reverse(text)}
    case _:
      None{}

def text_of(bytes: List<&2, U32>) -> Maybe<&2, String>:
  text_end(read_text(bytes, Reading{0n, 0, 0, ""}))

def width(+c: U32) -> Nat:
  Bool.pick(Nat, U32.is_lt(c, 128), 1n, Bool.pick(Nat, U32.is_lt(c, 2048), 2n, Bool.pick(Nat, U32.is_lt(c, 65536), 3n, 4n)))

def size(text: String, +n: Nat) -> Nat:
  match text:
    case SNil{}:
      n
    case SCon{Chr{c}, rest}:
      size(rest, Nat.add(width(c), n))

# ---------------------------------------------------------------------------
# Text without the blanks around it
# ---------------------------------------------------------------------------
# What Python's str.strip takes away.
def is_blank(+c: U32) -> Bool:
  Bool.or(Bool.or(Bool.and(U32.is_ge(c, 9), U32.is_le(c, 13)), Bool.and(U32.is_ge(c, 28), U32.is_le(c, 32))),
    Bool.and(U32.is_ge(c, 133), Bool.or(Bool.or(U32.is_eq(c, 133), Bool.or(U32.is_eq(c, 160), U32.is_eq(c, 5760))),
      Bool.or(Bool.and(U32.is_ge(c, 8192), U32.is_le(c, 8202)),
        Bool.or(Bool.or(U32.is_eq(c, 8232), U32.is_eq(c, 8233)), Bool.or(U32.is_eq(c, 8239), Bool.or(U32.is_eq(c, 8287), U32.is_eq(c, 12288))))))))

def first_is_blank(text: String) -> Bool:
  match text:
    case SNil{}:
      False{}
    case SCon{Chr{c}, _}:
      is_blank(c)

def trim_left(fuel: Nat, blank: Bool, text: String) -> String:
  match fuel blank text:
    case 1n+more True{} SCon{_, +rest}:
      trim_left(more, first_is_blank(rest), rest)
    case _ _ _:
      text

def trim(+text: String) -> String:
  +tail = trim_left(String.length(text), first_is_blank(text), text)
  +back = String.reverse(tail)
  String.reverse(trim_left(String.length(back), first_is_blank(back), back))

# ---------------------------------------------------------------------------
# A request arrives in pieces
# ---------------------------------------------------------------------------
# Bytes on the way in. What is read is kept with the last byte first. A head ends after \r\n\r\n: `left` says how
# much of that is still to come.
type Flow is Data:
  InHead{left: Nat, read: List<&2, U32>}
  InBody{left: Nat, read: List<&2, U32>}
  Whole{read: List<&2, U32>, rest: List<&2, U32>}
  Cut{}

def left_after(+left: Nat, +b: U32) -> Nat:
  Bool.pick(Nat, U32.is_eq(b, 13), Bool.pick(Nat, Nat.is_eq(left, 2n), 1n, 3n),
    Bool.pick(Nat, U32.is_eq(b, 10), Bool.pick(Nat, Nat.is_eq(left, 3n), 2n, Bool.pick(Nat, Nat.is_eq(left, 1n), 0n, 4n)), 4n))

def in_head(bytes: List<&2, U32>, left: Nat, read: List<&2, U32>) -> Flow:
  match bytes left:
    case rest 0n:
      Whole{read, rest}
    case Nil{} 1n+n:
      InHead{1n+n, read}
    case Con{+b, more} 1n+n:
      in_head(more, left_after(1n+n, b), b <> read)

def in_body(bytes: List<&2, U32>, left: Nat, read: List<&2, U32>) -> Flow:
  match bytes left:
    case rest 0n:
      Whole{read, rest}
    case Nil{} 1n+n:
      InBody{1n+n, read}
    case Con{b, more} 1n+n:
      in_body(more, n, b <> read)

def flow_on(flow: Flow, bytes: List<&2, U32>) -> Flow:
  match flow:
    case InHead{left, read}:
      in_head(bytes, left, read)
    case InBody{left, read}:
      in_body(bytes, left, read)
    case Whole{read, rest}:
      Whole{read, List.append(&2, U32, rest, bytes)}
    case Cut{}:
      Cut{}

# ---------------------------------------------------------------------------
# HTTP
# ---------------------------------------------------------------------------
type Head is Data:
  Asks{method: String, path: String, length: Maybe<&2, Nat>, chunked: Bool, close: Bool, expects: Bool}
  NoHead{}

def value_if(same: Bool, line: String, rest: Maybe<&2, String>) -> Maybe<&2, String>:
  match same:
    case True{}:
      Some{line}
    case False{}:
      rest

# The value of a header. `name` is in lower case and ends with a colon.
def header(lines: List<&2, String>, +name: String) -> Maybe<&2, String>:
  match lines:
    case Nil{}:
      None{}
    case +line <> rest:
      value_if(String.starts_with(String.to_lower(line), name), trim(String.drop(line, String.length(name))), header(rest, name))

def number(text: Maybe<&2, String>) -> Maybe<&2, Nat>:
  match text:
    case None{}:
      None{}
    case Some{t}:
      Nat.read(t)

def says(text: Maybe<&2, String>, word: String) -> Bool:
  match text:
    case None{}:
      False{}
    case Some{t}:
      String.contains(String.to_lower(t), word)

def head_from(first: List<&2, String>, +lines: List<&2, String>) -> Head:
  match first:
    case method <> path <> +version <> Nil{}:
      Bool.pick(Head, String.starts_with(version, "HTTP/1."),
        Asks{method, path, number(header(lines, "content-length:")), Maybe.is_some(&2, String, header(lines, "transfer-encoding:")),
          Bool.or(says(header(lines, "connection:"), "close"), String.eq(version, "HTTP/1.0")), says(header(lines, "expect:"), "100-continue")},
        NoHead{})
    case _:
      NoHead{}

def head_lines(lines: List<&2, String>) -> Head:
  match lines:
    case first <> rest:
      head_from(String.split(first, ' '), rest)
    case Nil{}:
      NoHead{}

def no_returns(text: String) -> String:
  match text:
    case SNil{}:
      ""
    case SCon{Chr{+c}, rest}:
      Bool.pick(String -> String, U32.is_eq(c, 13), x => x, x => SCon{Chr{c}, x})(no_returns(rest))

def head_text(text: Maybe<&2, String>) -> Head:
  match text:
    case None{}:
      NoHead{}
    case Some{t}:
      head_lines(String.split(no_returns(t), '\n'))

def head_of(bytes: List<&2, U32>) -> Head:
  head_text(text_of(bytes))

type Route is Data:
  Health{}
  Models{}
  Ask{}
  Nowhere{}

def route(+method: String, +path: String) -> Route:
  Bool.pick(Route, Bool.and(String.eq(method, "POST"), String.eq(path, "/v1/systemone")), Ask{},
    Bool.pick(Route, Bool.and(String.eq(method, "GET"), String.eq(path, "/health")), Health{},
      Bool.pick(Route, Bool.and(String.eq(method, "GET"), String.eq(path, "/v1/models")), Models{}, Nowhere{})))

# What to do after a head. Only `Read` leads to the model.
type Order is Data:
  TellHealth{}
  TellModels{}
  Read{length: Nat}
  NoLength{}
  TooLarge{}
  NotHere{}
  NotHttp{}

def read_if(small: Bool, length: Nat) -> Order:
  match small:
    case True{}:
      Read{length}
    case False{}:
      TooLarge{}

def order_for(route: Route, length: Maybe<&2, Nat>, chunked: Bool, +limit: Nat) -> Order:
  match route length chunked:
    case Health{} _ _:
      TellHealth{}
    case Models{} _ _:
      TellModels{}
    case Ask{} Some{+n} False{}:
      read_if(Nat.is_le(n, limit), n)
    case Ask{} _ _:
      NoLength{}
    case Nowhere{} _ _:
      NotHere{}

def order(head: Head, limit: Nat) -> Order:
  match head:
    case NoHead{}:
      NotHttp{}
    case Asks{method, path, length, chunked, _, _}:
      order_for(route(method, path), length, chunked, limit)

def closes(head: Head) -> Bool:
  match head:
    case NoHead{}:
      True{}
    case Asks{_, _, _, _, close, _}:
      close

def expects(head: Head) -> Bool:
  match head:
    case NoHead{}:
      False{}
    case Asks{_, _, _, _, _, expects}:
      expects
