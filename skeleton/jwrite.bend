# A writer adds a prefix. This holds even for internal tree fragments.
import Base
import ./json.bend as J
import ./json_laws.bend as L

# The mathlib string module imports an older Base string comparison.
def assoc(x: String, -a: String, -b: String) ->
  {x ++ (a ++ b) == (x ++ a) ++ b : String}:
  match x:
    case SNil{}:
      {==}
    case SCon{c, t}:
      Equal.cong(String, String, s => SCon{c, s}, t ++ (a ++ b), (t ++ a) ++ b, assoc(t, a, b))

def L.reading_goes_on(a, b, p):
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{c}, t}:
      L.reading_goes_on(t, b, J.step(p, c))

def low(n: Bool, t: Bool, r: Bool, b: Bool, f: Bool, +c: U32, +a: String) -> String:
  Bool.pick(String, n, "\\n" ++ a,
    Bool.pick(String, t, "\\t" ++ a,
      Bool.pick(String, r, "\\r" ++ a,
        Bool.pick(String, b, "\\b" ++ a,
          Bool.pick(String, f, "\\f" ++ a,
            "\\u00" ++ SCon{J.hex_digit((c / 16 : U32)), SCon{J.hex_digit((c % 16 : U32)), a}})))))

def low_append(n: Bool, t: Bool, r: Bool, b: Bool, f: Bool, -c: U32, -x: String, -y: String) ->
  {low(n, t, r, b, f, c, x ++ y) == low(n, t, r, b, f, c, x) ++ y : String}:
  match n t r b f:
    case True{} _ _ _ _:
      {==}
    case False{} True{} _ _ _:
      {==}
    case False{} False{} True{} _ _:
      {==}
    case False{} False{} False{} True{} _:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{}:
      {==}

def mark_append(mark: Bool, -c: U32, -a: String, -b: String) ->
  {J.quote_mark(mark, c, a ++ b) == J.quote_mark(mark, c, a) ++ b : String}:
  match mark:
    case True{}:
      {==}
    case False{}:
      {==}

def one_append(small: Bool, +c: U32, -a: String, -b: String) ->
  {J.quote_one(small, c, a ++ b) == J.quote_one(small, c, a) ++ b : String}:
  match small:
    case True{}:
      low_append(U32.is_eq(c, 10), U32.is_eq(c, 9), U32.is_eq(c, 13), U32.is_eq(c, 8), U32.is_eq(c, 12), c, a, b)
    case False{}:
      mark_append(Bool.or(U32.is_eq(c, 34), U32.is_eq(c, 92)), c, a, b)

def quoted(+s: String, +a: String, +b: String) ->
  {J.quote_all(s, a ++ b) == J.quote_all(s, a) ++ b : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      %Equal.sym(String, J.quote_all(t, a ++ b), J.quote_all(t, a) ++ b, quoted(t, a, b)) :
        {J.quote_one(U32.is_lt(c, 32), c, _) == J.quote_all(SCon{Chr{c}, t}, a) ++ b : String}
      one_append(U32.is_lt(c, 32), c, J.quote_all(t, a), b)

def quote_append(+s: String, +a: String, +b: String) ->
  {J.quote(s, a ++ b) == J.quote(s, a) ++ b : String}:
  Equal.cong(String, String, t => SCon{Chr{34}, t}, J.quote_all(s, a ++ b), J.quote_all(s, a) ++ b, quoted(s, a, b))

# Expose just the delimiter choice, so induction needs only the immediate children.
def suffix(+t: J.Json, +a: String) -> String:
  Bool.pick(String, L.is_end(t), a, "," ++ J.write(t, a))

def item(-h: J.Json, t: J.Json, -a: String) ->
  {J.write(J.JItem{h, t}, a) == J.write(h, suffix(t, a)) : String}:
  match t:
    case J.JEnd{}:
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
    case J.JField{_, _, _}:
      {==}

def field(-k: String, -v: J.Json, t: J.Json, -a: String) ->
  {J.write(J.JField{k, v, t}, a) == J.quote(k, ":" ++ J.write(v, suffix(t, a))) : String}:
  match t:
    case J.JEnd{}:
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
    case J.JField{_, _, _}:
      {==}

def suffix_append(last: Bool, -a: String, -b: String, -x: String, -y: String, e: {y == x ++ b : String}) ->
  {Bool.pick(String, last, a ++ b, "," ++ y) == Bool.pick(String, last, a, "," ++ x) ++ b : String}:
  match last:
    case True{}:
      {==}
    case False{}:
      Equal.cong(String, String, s => "," ++ s, y, x ++ b, e)

def L.writing_goes_before(x, a, b):
  match x:
    case J.JNull{}:
      {==}
    case J.JTruth{True{}}:
      {==}
    case J.JTruth{False{}}:
      {==}
    case J.JNumber{t}:
      assoc(t, a, b)
    case J.JText{t}:
      quote_append(t, a, b)
    case J.JList{+t}:
      %L.writing_goes_before(t, "]" ++ a, b) : {"[" ++ J.write(t, "]" ++ (a ++ b)) == "[" ++ _ : String}
      {==}
    case J.JObject{+t}:
      %L.writing_goes_before(t, "}" ++ a, b) : {"{" ++ J.write(t, "}" ++ (a ++ b)) == "{" ++ _ : String}
      {==}
    case J.JItem{+h, +t}:
      %Equal.sym(String, J.write(J.JItem{h, t}, a), J.write(h, suffix(t, a)), item(h, t, a)) :
        {J.write(J.JItem{h, t}, a ++ b) == _ ++ b : String}
      Equal.trans(String, J.write(J.JItem{h, t}, a ++ b), J.write(h, suffix(t, a ++ b)), J.write(h, suffix(t, a)) ++ b,
        item(h, t, a ++ b),
        Equal.trans(String, J.write(h, suffix(t, a ++ b)), J.write(h, suffix(t, a) ++ b), J.write(h, suffix(t, a)) ++ b,
          Equal.cong(String, String, s => J.write(h, s), suffix(t, a ++ b), suffix(t, a) ++ b,
            suffix_append(L.is_end(t), a, b, J.write(t, a), J.write(t, a ++ b), L.writing_goes_before(t, a, b))),
          L.writing_goes_before(h, suffix(t, a), b)))
    case J.JField{+k, +v, +t}:
      %Equal.sym(String, J.write(J.JField{k, v, t}, a), J.quote(k, ":" ++ J.write(v, suffix(t, a))), field(k, v, t, a)) :
        {J.write(J.JField{k, v, t}, a ++ b) == _ ++ b : String}
      Equal.trans(String, J.write(J.JField{k, v, t}, a ++ b), J.quote(k, ":" ++ J.write(v, suffix(t, a ++ b))),
        J.quote(k, ":" ++ J.write(v, suffix(t, a))) ++ b, field(k, v, t, a ++ b),
        Equal.trans(String, J.quote(k, ":" ++ J.write(v, suffix(t, a ++ b))), J.quote(k, (":" ++ J.write(v, suffix(t, a))) ++ b),
          J.quote(k, ":" ++ J.write(v, suffix(t, a))) ++ b,
          Equal.cong(String, String, s => J.quote(k, ":" ++ s), J.write(v, suffix(t, a ++ b)), J.write(v, suffix(t, a)) ++ b,
            Equal.trans(String, J.write(v, suffix(t, a ++ b)), J.write(v, suffix(t, a) ++ b), J.write(v, suffix(t, a)) ++ b,
              Equal.cong(String, String, s => J.write(v, s), suffix(t, a ++ b), suffix(t, a) ++ b,
                suffix_append(L.is_end(t), a, b, J.write(t, a), J.write(t, a ++ b), L.writing_goes_before(t, a, b))),
              L.writing_goes_before(v, suffix(t, a), b))),
          quote_append(k, ":" ++ J.write(v, suffix(t, a)), b)))
    case J.JEnd{}:
      {==}
