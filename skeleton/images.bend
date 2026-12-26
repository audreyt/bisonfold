import Base
import ./json.bend as J
import ./prompt.bend as P

# No file paths or remote fetches. Only the local worker sees compressed
# bytes. LF delimits frames and therefore cannot occur inside an image.
type Input is Data:
  TextOnly{}
  Pictures{count: Nat, data: String}
  Invalid{}

def data_url(x: J.Json) -> String:
  match x:
    case J.JText{url}:
      url
    case _:
      ""

def item(+x: J.Json) -> String:
  match x:
    case J.JObject{+fields}:
      "data:" ++ data_url(P.get_in(fields, "mediaType")) ++ ";base64," ++ data_url(P.get_in(fields, "base64"))
    case other:
      data_url(other)

def prepend(ok: Bool, url: String, tail: Input) -> Input:
  match ok tail:
    case True{} TextOnly{}:
      Pictures{1n, url}
    case True{} Pictures{n, rest}:
      Pictures{1n+n, url ++ "\n" ++ rest}
    case _ _:
      Invalid{}

def collect(xs: J.Json, fuel: Nat) -> Input:
  match xs fuel:
    case J.JEnd{} _:
      TextOnly{}
    case J.JItem{h, rest} 1n+n:
      +url = item(h)
      prepend(Bool.and(String.starts_with(url, "data:image/"), Bool.not(String.contains(url, "\n"))), url, collect(rest, n))
    case _ _:
      Invalid{}

def parse(x: J.Json) -> Input:
  match x:
    case J.JNull{}:
      TextOnly{}
    case J.JList{xs}:
      collect(xs, 4n)
    case _:
      Invalid{}

def before(input: Input, state: J.Json) -> String:
  match input:
    case Pictures{_, _}:
      "\n<state>\n" ++ P.state_text(state) ++ "\n</state>\n\n"
    case _:
      P.before(state)

def valid(counts: List<&2, U32>, n: Nat) -> Bool:
  match counts n:
    case Nil{} 0n:
      True{}
    case +x <> rest 1n+m:
      Bool.and(Bool.and(U32.is_gt(x, 0), U32.is_le(x, 560)), valid(rest, m))
    case _ _:
      False{}

# Gemma 4: BOI, one placeholder per projected row, EOI. The text tokenizer
# never receives these markers. Counts are validated before allocation.
def insert(counts: List<&2, U32>, rest: List<&2, U32>) -> List<&2, U32>:
  match counts:
    case Nil{}:
      rest
    case n <> tail:
      255999 <> List.append(&2, U32, List.replicate(U32, U32.to_nat(n), 258880), 258882 <> insert(tail, rest))

# This tag is NOT a token. It goes only to session.find / session.admit.
# Zero is the text domain; nonzero IDs identify ordered sequences of bytes.
def signature(id: U32, tokens: List<&2, U32>) -> List<&2, U32>:
  id <> tokens

def operation(id: U32) -> U32:
  Bool.pick(U32, U32.is_eq(id, 0), 2, 5)

def count(input: Input) -> Nat:
  match input:
    case Pictures{n, _}:
      n
    case _:
      0n
