import Base
import ./json.bend as J
import ./json_laws.bend as L
import ./jwrite.bend as W
import ./jvalue.bend as V
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B

# Each child supplies a proof for every possible continuation. The delimiter
# belongs to its parent: consuming it either extends or pops the top frame.
def Value(-x: J.Json) -> Type:
  @+n: U32 -> @+r: String -> @+s: List<&2, J.Frame> ->
    {L.is_after(J.sort(n)) == True{} : Bool} -> V.value(x, n, r, s)

def Items(-x: J.Json) -> Type:
  @+r: String -> @+b: J.Json -> @+s: List<&2, J.Frame> -> {L.is_end(x) == False{} : Bool} ->
    {J.run(J.write(x, "]" ++ r), V.start(J.InList{b} <> s)) == J.run(r, J.At{J.After{}, s, J.JList{J.turn(b, x)}}) : J.Parse}

def keys(b: J.Json, s: List<&2, J.Frame>) -> J.Parse:
  J.At{J.WantKey{}, J.InObject{b, ""} <> s, J.JNull{}}

def Fields(-x: J.Json) -> Type:
  @+r: String -> @+b: J.Json -> @+s: List<&2, J.Frame> -> {L.is_end(x) == False{} : Bool} ->
    {J.run(J.write(x, "}" ++ r), keys(b, s)) == J.run(r, J.At{J.After{}, s, J.JObject{J.turn(b, x)}}) : J.Parse}

def End(last: Bool, -t: J.Json) -> Type:
  match last:
    case True{}:
      {t == J.JEnd{} : J.Json}
    case False{}:
      {L.is_end(t) == False{} : Bool}

def inspect(t: J.Json) -> End(L.is_end(t), t):
  match t:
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

def comma(+t: J.Json, +r: String, more: {L.is_end(t) == False{} : Bool}) ->
  {W.suffix(t, r) == "," ++ J.write(t, r) : String}:
  %more : {W.suffix(t, r) == Bool.pick(String, _, r, "," ++ J.write(t, r)) : String}
  {==}

def next_item(+h: J.Json, +t: J.Json, +r: String, more: {L.is_end(t) == False{} : Bool}) ->
  {J.write(J.JItem{h, t}, r) == J.write(h, "," ++ J.write(t, r)) : String}:
  Equal.trans(String, J.write(J.JItem{h, t}, r), J.write(h, W.suffix(t, r)), J.write(h, "," ++ J.write(t, r)),
    W.item(h, t, r), Equal.cong(String, String, a => J.write(h, a), W.suffix(t, r), "," ++ J.write(t, r), comma(t, r, more)))

def next_field(+k: String, +h: J.Json, +t: J.Json, +r: String, more: {L.is_end(t) == False{} : Bool}) ->
  {J.write(J.JField{k, h, t}, r) == J.quote(k, ":" ++ J.write(h, "," ++ J.write(t, r))) : String}:
  Equal.trans(String, J.write(J.JField{k, h, t}, r), J.quote(k, ":" ++ J.write(h, W.suffix(t, r))),
    J.quote(k, ":" ++ J.write(h, "," ++ J.write(t, r))), W.field(k, h, t, r),
    Equal.cong(String, String, a => J.quote(k, ":" ++ J.write(h, a)), W.suffix(t, r), "," ++ J.write(t, r), comma(t, r, more)))

def twice_no(a: Bool, no: {a == False{} : Bool}, -P: Type, f: {a == False{} : Bool} -> {a == False{} : Bool} -> P) -> P:
  match a:
    case True{}:
      Empty.absurd(P, B.true_ne_false(no))
    case False{}:
      f({==}, {==})

def item(last: Bool, +h: J.Json, +t: J.Json, e: End(last, t), head: Value(h), tail: Items(t)) ->
  Items(J.JItem{h, t}):
  match last:
    case True{}:
      %Equal.sym(J.Json, t, J.JEnd{}, e) : Items(J.JItem{h, _})
      +r => +b => +s => some => head(93, r, J.InList{b} <> s, {==})
    case False{}:
      twice_no(L.is_end(t), e, Items(J.JItem{h, t}), one => two => +r => +b => +s => some => (
        %Equal.sym(String, J.write(J.JItem{h, t}, "]" ++ r), J.write(h, "," ++ J.write(t, "]" ++ r)), next_item(h, t, "]" ++ r, one)) :
          {J.run(_, V.start(J.InList{b} <> s)) == J.run(r, J.At{J.After{}, s, J.JList{J.turn(b, J.JItem{h, t})}}) : J.Parse}
        Equal.trans(J.Parse,
          J.run(J.write(h, "," ++ J.write(t, "]" ++ r)), V.start(J.InList{b} <> s)),
          J.run(J.write(t, "]" ++ r), V.start(J.InList{J.JItem{h, b}} <> s)),
          J.run(r, J.At{J.After{}, s, J.JList{J.turn(b, J.JItem{h, t})}}),
          head(44, J.write(t, "]" ++ r), J.InList{b} <> s, {==}),
          tail(r, J.JItem{h, b}, s, two))))

def field(last: Bool, +k: String, +h: J.Json, +t: J.Json, e: End(last, t), key: {L.solid(k) == True{} : Bool},
  head: Value(h), tail: Fields(t)) -> Fields(J.JField{k, h, t}):
  match last:
    case True{}:
      %Equal.sym(J.Json, t, J.JEnd{}, e) : Fields(J.JField{k, h, _})
      +r => +b => +s => some => Equal.trans(J.Parse,
        J.run(J.write(J.JField{k, h, J.JEnd{}}, "}" ++ r), keys(b, s)),
        J.run(J.write(h, "}" ++ r), V.start(J.InObject{b, k} <> s)),
        J.run(r, J.At{J.After{}, s, J.JObject{J.turn(b, J.JField{k, h, J.JEnd{}})}}),
        V.key_read(k, J.write(h, "}" ++ r), b, s, key),
        head(125, r, J.InObject{b, k} <> s, {==}))
    case False{}:
      twice_no(L.is_end(t), e, Fields(J.JField{k, h, t}), one => two => +r => +b => +s => some => (
        +a = J.write(t, "}" ++ r)
        %Equal.sym(String, J.write(J.JField{k, h, t}, "}" ++ r), J.quote(k, ":" ++ J.write(h, "," ++ a)), next_field(k, h, t, "}" ++ r, one)) :
          {J.run(_, keys(b, s)) == J.run(r, J.At{J.After{}, s, J.JObject{J.turn(b, J.JField{k, h, t})}}) : J.Parse}
        Equal.trans(J.Parse,
          J.run(J.quote(k, ":" ++ J.write(h, "," ++ a)), keys(b, s)),
          J.run(J.write(h, "," ++ a), V.start(J.InObject{b, k} <> s)),
          J.run(r, J.At{J.After{}, s, J.JObject{J.turn(b, J.JField{k, h, t})}}),
          V.key_read(k, J.write(h, "," ++ a), b, s, key),
          Equal.trans(J.Parse,
            J.run(J.write(h, "," ++ a), V.start(J.InObject{b, k} <> s)),
            J.run(a, keys(J.JField{k, h, b}, s)),
            J.run(r, J.At{J.After{}, s, J.JObject{J.turn(b, J.JField{k, h, t})}}),
            head(44, a, J.InObject{b, k} <> s, {==}),
            tail(r, J.JField{k, h, b}, s, two)))))

# First and FirstKey also admit the empty list or object. Once we know the
# first child exists, starting in the ordinary nonempty mode is equivalent.
def first_item(+h: J.Json, +t: J.Json, +r: String, +s: List<&2, J.Frame>, valid: {L.fine(h, L.Value{}) == True{} : Bool}) ->
  V.same_first(J.JItem{h, t}, r, s):
  %Equal.sym(String, J.write(J.JItem{h, t}, r), J.write(h, W.suffix(t, r)), W.item(h, t, r)) :
    {J.run(_, J.At{J.First{}, s, J.JNull{}}) == J.run(_, V.start(s)) : J.Parse}
  L.the_first_value_is_like_any(h, W.suffix(t, r), s, valid)

def first_key(+k: String, +h: J.Json, +t: J.Json, +r: String, +s: List<&2, J.Frame>) ->
  {J.run(J.write(J.JField{k, h, t}, r), J.At{J.FirstKey{}, s, J.JNull{}}) ==
   J.run(J.write(J.JField{k, h, t}, r), J.At{J.WantKey{}, s, J.JNull{}}) : J.Parse}:
  %Equal.sym(String, J.write(J.JField{k, h, t}, r), J.quote(k, ":" ++ J.write(h, W.suffix(t, r))), W.field(k, h, t, r)) :
    {J.run(_, J.At{J.FirstKey{}, s, J.JNull{}}) == J.run(_, J.At{J.WantKey{}, s, J.JNull{}}) : J.Parse}
  {==}

def array(+xs: J.Json, valid: {L.fine(xs, L.Items{}) == True{} : Bool}, ih: Items(xs)) -> Value(J.JList{xs}):
  match xs:
    case J.JEnd{}:
      +n => +r => +s => end => {==}
    case J.JItem{+h, +t}:
      +n => +r => +s => end => (
        +x = {J.JItem{h, t} : J.Json}
        +a = {SCon{Chr{n}, r} : String}
        +frames = {J.InList{J.JEnd{}} <> s : List<&2, J.Frame>}
        Equal.trans(J.Parse,
          J.run(J.write(J.JList{x}, a), V.start(s)),
          J.run(J.write(x, "]" ++ a), V.start(frames)),
          J.run(r, J.after(J.sort(n), s, J.JList{x})),
          first_item(h, t, "]" ++ a, frames, B.eq_true_of_and_left(L.fine(h, L.Value{}), L.fine(t, L.Items{}), valid)),
          ih(a, J.JEnd{}, s, {==})))
    case J.JNull{}:
      V.impossible(Value(J.JList{J.JNull{}}), valid)
    case J.JTruth{b}:
      V.impossible(Value(J.JList{J.JTruth{b}}), valid)
    case J.JNumber{t}:
      V.impossible(Value(J.JList{J.JNumber{t}}), valid)
    case J.JText{t}:
      V.impossible(Value(J.JList{J.JText{t}}), valid)
    case J.JList{t}:
      V.impossible(Value(J.JList{J.JList{t}}), valid)
    case J.JObject{t}:
      V.impossible(Value(J.JList{J.JObject{t}}), valid)
    case J.JField{k, h, t}:
      V.impossible(Value(J.JList{J.JField{k, h, t}}), valid)

def object(+xs: J.Json, valid: {L.fine(xs, L.Fields{}) == True{} : Bool}, ih: Fields(xs)) -> Value(J.JObject{xs}):
  match xs:
    case J.JEnd{}:
      +n => +r => +s => end => {==}
    case J.JField{+k, +h, +t}:
      +n => +r => +s => end => (
        +x = {J.JField{k, h, t} : J.Json}
        +a = {SCon{Chr{n}, r} : String}
        Equal.trans(J.Parse,
          J.run(J.write(J.JObject{x}, a), V.start(s)),
          J.run(J.write(x, "}" ++ a), keys(J.JEnd{}, s)),
          J.run(r, J.after(J.sort(n), s, J.JObject{x})),
          first_key(k, h, t, "}" ++ a, J.InObject{J.JEnd{}, ""} <> s),
          ih(a, J.JEnd{}, s, {==})))
    case J.JNull{}:
      V.impossible(Value(J.JObject{J.JNull{}}), valid)
    case J.JTruth{b}:
      V.impossible(Value(J.JObject{J.JTruth{b}}), valid)
    case J.JNumber{t}:
      V.impossible(Value(J.JObject{J.JNumber{t}}), valid)
    case J.JText{t}:
      V.impossible(Value(J.JObject{J.JText{t}}), valid)
    case J.JList{t}:
      V.impossible(Value(J.JObject{J.JList{t}}), valid)
    case J.JObject{t}:
      V.impossible(Value(J.JObject{J.JObject{t}}), valid)
    case J.JItem{h, t}:
      V.impossible(Value(J.JObject{J.JItem{h, t}}), valid)
