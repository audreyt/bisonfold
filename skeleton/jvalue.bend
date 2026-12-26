# Scalar values. A number needs its following delimiter to leave Bare mode.
import Base
import ./json.bend as J
import ./json_laws.bend as L
import ./jnum.bend as Num
import ./jtext.bend as Text
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B

def start(s: List<&2, J.Frame>) -> J.Parse:
  J.At{J.Want{}, s, J.JNull{}}

def value(x: J.Json, +n: U32, +r: String, +s: List<&2, J.Frame>) -> Type:
  {J.run(J.write(x, SCon{Chr{n}, r}), start(s)) == J.run(r, J.after(J.sort(n), s, x)) : J.Parse}

def plain(u: J.Sort, h: {L.is_plain(u) == True{} : Bool}) -> {u == J.Plain{} : J.Sort}:
  match u:
    case J.Plain{}:
      {==}
    case J.Space{}:
      Empty.absurd({J.Space{} == J.Plain{} : J.Sort}, B.false_ne_true(h))
    case J.Quote{}:
      Empty.absurd({J.Quote{} == J.Plain{} : J.Sort}, B.false_ne_true(h))
    case J.Comma{}:
      Empty.absurd({J.Comma{} == J.Plain{} : J.Sort}, B.false_ne_true(h))
    case J.Colons{}:
      Empty.absurd({J.Colons{} == J.Plain{} : J.Sort}, B.false_ne_true(h))
    case J.OpenList{}:
      Empty.absurd({J.OpenList{} == J.Plain{} : J.Sort}, B.false_ne_true(h))
    case J.CloseList{}:
      Empty.absurd({J.CloseList{} == J.Plain{} : J.Sort}, B.false_ne_true(h))
    case J.OpenObject{}:
      Empty.absurd({J.OpenObject{} == J.Plain{} : J.Sort}, B.false_ne_true(h))
    case J.CloseObject{}:
      Empty.absurd({J.CloseObject{} == J.Plain{} : J.Sort}, B.false_ne_true(h))
    case J.Backslash{}:
      Empty.absurd({J.Backslash{} == J.Plain{} : J.Sort}, B.false_ne_true(h))
    case J.Control{}:
      Empty.absurd({J.Control{} == J.Plain{} : J.Sort}, B.false_ne_true(h))

def first_number(+c: U32, +t: String, +r: String, +s: List<&2, J.Frame>, valid: {L.number_ok(SCon{Chr{c}, t}) == True{} : Bool}) ->
  {J.run(SCon{Chr{c}, t} ++ r, J.At{J.First{}, s, J.JNull{}}) == J.run(SCon{Chr{c}, t} ++ r, start(s)) : J.Parse}:
  head = B.eq_true_of_and_left(L.is_plain(J.sort(c)), L.all_plain(t), L.a_number_is_plain(SCon{Chr{c}, t}, J.NStart{}, valid))
  %Equal.sym(J.Sort, J.sort(c), J.Plain{}, plain(J.sort(c), head)) :
    {J.run(t ++ r, J.first(_, c, s)) == J.run(t ++ r, J.begin(_, c, s, J.Want{})) : J.Parse}
  {==}

def impossible(-A: Type, bad: {False{} == True{} : Bool}) -> A:
  Empty.absurd(A, B.false_ne_true(bad))

def same_first(+x: J.Json, +r: String, +s: List<&2, J.Frame>) -> Type:
  {J.run(J.write(x, r), J.At{J.First{}, s, J.JNull{}}) == J.run(J.write(x, r), start(s)) : J.Parse}

def L.the_first_value_is_like_any(x, rest, stack, real):
  match x:
    case J.JNull{}:
      {==}
    case J.JTruth{True{}}:
      {==}
    case J.JTruth{False{}}:
      {==}
    case J.JNumber{SNil{}}:
      impossible(same_first(J.JNumber{""}, rest, stack), real)
    case J.JNumber{SCon{Chr{c}, t}}:
      first_number(c, t, rest, stack, real)
    case J.JText{_}:
      {==}
    case J.JList{_}:
      {==}
    case J.JObject{_}:
      {==}
    case J.JItem{h, t}:
      impossible(same_first(J.JItem{h, t}, rest, stack), real)
    case J.JField{k, v, t}:
      impossible(same_first(J.JField{k, v, t}, rest, stack), real)
    case J.JEnd{}:
      impossible(same_first(J.JEnd{}, rest, stack), real)

def terminated(+u: J.Sort, -c: U32, -t: String, +s: List<&2, J.Frame>) -> Type:
  {J.bare_on(u, c, t, s) == J.bare_end(J.bare(String.reverse(t)), u, s) : J.Parse}

def delimiter(u: J.Sort, -c: U32, -t: String, -s: List<&2, J.Frame>, h: {L.is_after(u) == True{} : Bool}) ->
  terminated(u, c, t, s):
  match u:
    case J.Plain{}:
      impossible(terminated(J.Plain{}, c, t, s), h)
    case J.Space{}:
      {==}
    case J.Comma{}:
      {==}
    case J.CloseList{}:
      {==}
    case J.CloseObject{}:
      {==}
    case J.Quote{}:
      {==}
    case J.Colons{}:
      {==}
    case J.OpenList{}:
      {==}
    case J.OpenObject{}:
      {==}
    case J.Backslash{}:
      {==}
    case J.Control{}:
      {==}

def scalar(+x: J.Json, +t: String, +n: U32, +s: List<&2, J.Frame>,
  parsed: {J.bare(String.reverse(t)) == Some{x} : Maybe<&2, J.Json>}, end: {L.is_after(J.sort(n)) == True{} : Bool}) ->
  {J.bare_on(J.sort(n), n, t, s) == J.after(J.sort(n), s, x) : J.Parse}:
  %parsed : {J.bare_on(J.sort(n), n, t, s) == J.bare_end(_, J.sort(n), s) : J.Parse}
  delimiter(J.sort(n), n, t, s, end)

def number_end(+t: String, +n: U32, +r: String, +s: List<&2, J.Frame>, valid: {L.number_ok(t) == True{} : Bool},
  end: {L.is_after(J.sort(n)) == True{} : Bool}) ->
  {J.run(SCon{Chr{n}, r}, J.At{J.Bare{String.reverse(t)}, s, J.JNull{}}) == J.run(r, J.after(J.sort(n), s, J.JNumber{t})) : J.Parse}:
  Equal.cong(J.Parse, J.Parse, p => J.run(r, p), J.bare_on(J.sort(n), n, String.reverse(t), s), J.after(J.sort(n), s, J.JNumber{t}),
    scalar(J.JNumber{t}, String.reverse(t), n, s,
      Equal.trans(Maybe<&2, J.Json>, J.bare(String.reverse(String.reverse(t))), J.bare(t), Some{J.JNumber{t}},
        Equal.cong(String, Maybe<&2, J.Json>, x => J.bare(x), String.reverse(String.reverse(t)), t, Text.twice(t)),
        L.a_number_is_a_number(t, valid)), end))

def number(+t: String, +n: U32, +r: String, +s: List<&2, J.Frame>, valid: {L.number_ok(t) == True{} : Bool},
  end: {L.is_after(J.sort(n)) == True{} : Bool}) -> value(J.JNumber{t}, n, r, s):
  match t:
    case SNil{}:
      impossible(value(J.JNumber{""}, n, r, s), valid)
    case SCon{Chr{+c}, +a}:
      +digits = {SCon{Chr{c}, a} : String}
      Text.twice_yes(L.number_ok(digits), valid, value(J.JNumber{digits}, n, r, s),
        one => two => Text.both(L.is_plain(J.sort(c)), L.all_plain(a), L.a_number_is_plain(digits, J.NStart{}, one),
          value(J.JNumber{digits}, n, r, s),
          head => tail => (
            %Equal.sym(J.Sort, J.sort(c), J.Plain{}, plain(J.sort(c), head)) :
              {J.run(a ++ SCon{Chr{n}, r}, J.begin(_, c, s, J.Want{})) == J.run(r, J.after(J.sort(n), s, J.JNumber{digits})) : J.Parse}
            Equal.trans(J.Parse,
              J.run(a ++ SCon{Chr{n}, r}, J.At{J.Bare{SCon{Chr{c}, ""}}, s, J.JNull{}}),
              J.run(SCon{Chr{n}, r}, J.At{J.Bare{String.reverse(digits)}, s, J.JNull{}}),
              J.run(r, J.after(J.sort(n), s, J.JNumber{digits})),
              L.plain_text_is_kept(a, SCon{Chr{n}, r}, SCon{Chr{c}, ""}, s, tail),
              number_end(digits, n, r, s, two, end)))))

def text(+t: String, +r: String, +key: Bool, +s: List<&2, J.Frame>, valid: {L.solid(t) == True{} : Bool}) ->
  {J.run(J.quote_all(t, r), L.in_text(key, "", s)) == J.run(r, J.end_text(key, String.reverse(t), s)) : J.Parse}:
  L.a_text_is_read(t, r, key, "", s, valid, {==})

def string_value(+t: String, +n: U32, +r: String, +s: List<&2, J.Frame>, valid: {L.solid(t) == True{} : Bool}) ->
  value(J.JText{t}, n, r, s):
  Text.twice_yes(L.solid(t), valid, value(J.JText{t}, n, r, s),
    one => two => (
      %L.a_text_is_finished(t, one) :
        {J.run(J.write(J.JText{t}, SCon{Chr{n}, r}), start(s)) == J.run(r, J.after(J.sort(n), s, J.JText{_})) : J.Parse}
      text(t, SCon{Chr{n}, r}, False{}, s, two)))

def key_read(+k: String, +r: String, +b: J.Json, +s: List<&2, J.Frame>, valid: {L.solid(k) == True{} : Bool}) ->
  {J.run(J.quote(k, ":" ++ r), J.At{J.WantKey{}, J.InObject{b, ""} <> s, J.JNull{}}) ==
    J.run(r, start(J.InObject{b, k} <> s)) : J.Parse}:
  Text.twice_yes(L.solid(k), valid,
    {J.run(J.quote(k, ":" ++ r), J.At{J.WantKey{}, J.InObject{b, ""} <> s, J.JNull{}}) ==
      J.run(r, start(J.InObject{b, k} <> s)) : J.Parse},
    one => two => (
      %L.a_text_is_finished(k, one) :
        {J.run(J.quote(k, ":" ++ r), J.At{J.WantKey{}, J.InObject{b, ""} <> s, J.JNull{}}) ==
          J.run(r, start(J.InObject{b, _} <> s)) : J.Parse}
      text(k, ":" ++ r, True{}, J.InObject{b, ""} <> s, two)))
