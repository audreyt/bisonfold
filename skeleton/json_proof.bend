# Entry point for all twenty JSON laws. The proof is about the server's
# parser and writer, not a separate model. Check: bend json_proof.bend --verdict
import Base
import ./json.bend as J
import ./json_laws.bend as L
import ./jwrite.bend as W
import ./jtext.bend as T
import ./jvalue.bend as V
import ./jcontainers.bend as C
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B

def claim(-x: J.Json, p: L.Place) -> Type:
  match p:
    case L.Value{}:
      C.Value(x)
    case L.Items{}:
      C.Items(x)
    case L.Fields{}:
      C.Fields(x)

# One structural induction, with three possible positions in the JSON tree.
def read(+x: J.Json, p: L.Place, real: {L.fine(x, p) == True{} : Bool}) -> claim(x, p):
  match x p:
    case J.JNull{} L.Value{}:
      +n => +r => +s => end => Equal.cong(J.Parse, J.Parse, a => J.run(r, a),
        J.bare_on(J.sort(n), n, "llun", s), J.after(J.sort(n), s, J.JNull{}),
        V.scalar(J.JNull{}, "llun", n, s, {==}, end))
    case J.JTruth{True{}} L.Value{}:
      +n => +r => +s => end => Equal.cong(J.Parse, J.Parse, a => J.run(r, a),
        J.bare_on(J.sort(n), n, "eurt", s), J.after(J.sort(n), s, J.JTruth{True{}}),
        V.scalar(J.JTruth{True{}}, "eurt", n, s, {==}, end))
    case J.JTruth{False{}} L.Value{}:
      +n => +r => +s => end => Equal.cong(J.Parse, J.Parse, a => J.run(r, a),
        J.bare_on(J.sort(n), n, "eslaf", s), J.after(J.sort(n), s, J.JTruth{False{}}),
        V.scalar(J.JTruth{False{}}, "eslaf", n, s, {==}, end))
    case J.JNumber{+t} L.Value{}:
      +n => +r => +s => end => V.number(t, n, r, s, real, end)
    case J.JText{+t} L.Value{}:
      +n => +r => +s => end => V.string_value(t, n, r, s, real)
    case J.JList{+t} L.Value{}:
      T.twice_yes(L.fine(t, L.Items{}), real, C.Value(J.JList{t}),
        one => two => C.array(t, one, read(t, L.Items{}, two)))
    case J.JObject{+t} L.Value{}:
      T.twice_yes(L.fine(t, L.Fields{}), real, C.Value(J.JObject{t}),
        one => two => C.object(t, one, read(t, L.Fields{}, two)))
    case J.JItem{+h, +t} L.Items{}:
      T.both(L.fine(h, L.Value{}), L.fine(t, L.Items{}), real, C.Items(J.JItem{h, t}),
        head => tail => C.item(L.is_end(t), h, t, C.inspect(t), read(h, L.Value{}, head), read(t, L.Items{}, tail)))
    case J.JField{+k, +h, +t} L.Fields{}:
      T.both(L.solid(k), Bool.and(L.fine(h, L.Value{}), L.fine(t, L.Fields{})), real, C.Fields(J.JField{k, h, t}),
        key => pair => T.both(L.fine(h, L.Value{}), L.fine(t, L.Fields{}), pair, C.Fields(J.JField{k, h, t}),
          head => tail => C.field(L.is_end(t), k, h, t, C.inspect(t), key, read(h, L.Value{}, head), read(t, L.Fields{}, tail))))
    case J.JEnd{} L.Items{}:
      +r => +b => +s => some => Empty.absurd(
        {J.run("]" ++ r, V.start(J.InList{b} <> s)) == J.run(r, J.At{J.After{}, s, J.JList{J.turn(b, J.JEnd{})}}) : J.Parse},
        B.true_ne_false(some))
    case J.JEnd{} L.Fields{}:
      +r => +b => +s => some => Empty.absurd(
        {J.run("}" ++ r, C.keys(b, s)) == J.run(r, J.At{J.After{}, s, J.JObject{J.turn(b, J.JEnd{})}}) : J.Parse},
        B.true_ne_false(some))
    case J.JEnd{} L.Value{}:
      V.impossible(C.Value(J.JEnd{}), real)
    case J.JItem{h, t} L.Value{}:
      V.impossible(C.Value(J.JItem{h, t}), real)
    case J.JField{k, h, t} L.Value{}:
      V.impossible(C.Value(J.JField{k, h, t}), real)
    case J.JItem{h, t} L.Fields{}:
      V.impossible(C.Fields(J.JItem{h, t}), real)
    case J.JField{k, h, t} L.Items{}:
      V.impossible(C.Items(J.JField{k, h, t}), real)
    case J.JNull{} L.Items{}:
      V.impossible(C.Items(J.JNull{}), real)
    case J.JNull{} L.Fields{}:
      V.impossible(C.Fields(J.JNull{}), real)
    case J.JTruth{b} L.Items{}:
      V.impossible(C.Items(J.JTruth{b}), real)
    case J.JTruth{b} L.Fields{}:
      V.impossible(C.Fields(J.JTruth{b}), real)
    case J.JNumber{t} L.Items{}:
      V.impossible(C.Items(J.JNumber{t}), real)
    case J.JNumber{t} L.Fields{}:
      V.impossible(C.Fields(J.JNumber{t}), real)
    case J.JText{t} L.Items{}:
      V.impossible(C.Items(J.JText{t}), real)
    case J.JText{t} L.Fields{}:
      V.impossible(C.Fields(J.JText{t}), real)
    case J.JList{t} L.Items{}:
      V.impossible(C.Items(J.JList{t}), real)
    case J.JList{t} L.Fields{}:
      V.impossible(C.Fields(J.JList{t}), real)
    case J.JObject{t} L.Items{}:
      V.impossible(C.Items(J.JObject{t}), real)
    case J.JObject{t} L.Fields{}:
      V.impossible(C.Fields(J.JObject{t}), real)

def L.a_value_is_read(x, next, rest, stack, real, ends):
  read(x, L.Value{}, real, next, rest, stack, ends)

def L.the_items_are_read(x, rest, before, stack, real, some):
  read(x, L.Items{}, real, rest, before, stack, some)

def L.the_fields_are_read(x, rest, before, stack, real, some):
  read(x, L.Fields{}, real, rest, before, stack, some)

# parse supplies one final space; writing that space as the continuation
# instead is precisely the composition of the writer and reader prefix laws.
def trailing_space(+x: J.Json) ->
  {J.run(J.write(x, " "), V.start(Nil{})) == J.step(J.run(J.write(x, ""), V.start(Nil{})), 32) : J.Parse}:
  %Equal.sym(String, J.write(x, " "), J.write(x, "") ++ " ", L.writing_goes_before(x, "", " ")) :
    {J.run(_, V.start(Nil{})) == J.step(J.run(J.write(x, ""), V.start(Nil{})), 32) : J.Parse}
  L.reading_goes_on(J.write(x, ""), " ", V.start(Nil{}))

def L.what_is_written_is_read(x, real):
  %trailing_space(x) : {J.result(_) == Some{x} : Maybe<&2, J.Json>}
  Equal.cong(J.Parse, Maybe<&2, J.Json>, p => J.result(p),
    J.run(J.write(x, " "), V.start(Nil{})), J.At{J.After{}, Nil{}, x},
    L.a_value_is_read(x, 32, "", Nil{}, real, {==}))
