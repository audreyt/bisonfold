import Base
import ./wire.bend as W
import ./wire_laws.bend as L
import ./wproof_bits.bend as X
import ./wproof_div.bend as D
import ./wproof_bounds.bend as H
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B

# Only the three to five payload bits of the leading byte are inspected.
# In particular 0 and 1 would be overlong two-byte leads, and a four-byte
# lead above 4 would exceed the Unicode limit.
def first2(q: U32, text: String) -> Type:
  {W.lead(U32.add(192, q), text) == W.Reading{1n, q, 128, text} : W.Text}

def tag2(+b6: Bool, +b7: Bool, +b8: Bool, +b9: Bool, +b10: Bool, -text: String,
    h: {Cmp.is_lt(Word.cmp(25n, WCon{b7, WCon{b8, WCon{b9, WCon{b10, Word.zero(21n)}}}}, WCon{True{}, Word.zero(24n)})) == False{} : Bool}) ->
    first2(U32{WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, Word.zero(27n)}}}}}}, text):
  match b6 b7 b8 b9 b10:
    case False{} False{} False{} False{} False{}:
      Empty.absurd(first2(0, text), B.true_ne_false()(h))
    case True{} False{} False{} False{} False{}:
      Empty.absurd(first2(1, text), B.true_ne_false()(h))
    case False{} True{} False{} False{} False{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} True{} False{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} True{}:
      {==}

def first3(q: U32, text: String) -> Type:
  {W.lead(U32.add(224, q), text) == W.Reading{2n, q, 2048, text} : W.Text}

def tag3(+b12: Bool, +b13: Bool, +b14: Bool, +b15: Bool, -text: String) ->
    first3(U32{WCon{b12, WCon{b13, WCon{b14, WCon{b15, Word.zero(28n)}}}}}, text):
  match b12 b13 b14 b15:
    case False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case False{} False{} True{} False{}:
      {==}
    case True{} False{} True{} False{}:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} True{}:
      {==}
    case True{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{}:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{}:
      {==}

def first4(q: U32, text: String) -> Type:
  {W.lead(U32.add(240, q), text) == W.Reading{3n, q, 65536, text} : W.Text}

def tag4(+b18: Bool, +b19: Bool, +b20: Bool, -b16: Bool, -b17: Bool, -text: String,
    h: {Cmp.is_lt(Word.cmp(16n, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, Word.zero(11n)}}}}}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(11n)}}}}})) == True{} : Bool}) ->
    first4(U32{WCon{b18, WCon{b19, WCon{b20, Word.zero(29n)}}}}, text):
  match b18 b19 b20:
    case False{} False{} False{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} False{}:
      {==}
    case True{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case True{} False{} True{}:
      Empty.absurd(first4(5, text), B.false_ne_true()(h))
    case False{} True{} True{}:
      Empty.absurd(first4(6, text), B.false_ne_true()(h))
    case True{} True{} True{}:
      Empty.absurd(first4(7, text), B.false_ne_true()(h))

# Every 11-bit value lies below both the surrogate block and the scalar limit.
def unicode2(+x: Word(11n)) -> {L.is_unicode(U32{X.join(11n, 21n, x, Word.zero(21n))}) == True{} : Bool}:
  +c = {U32{X.join(11n, 21n, x, Word.zero(21n))} : U32}
  %Equal.sym(Bool, U32.is_lt(c, 1114112), True{}, X.lt(11n, 21n, x, Word.zero(21n), WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(11n)}}}}}}}}}})) :
    {Bool.and(_, Bool.or(U32.is_lt(c, 55296), U32.is_ge(c, 57344))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(c, 55296), True{}, X.lt(11n, 21n, x, Word.zero(21n), WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, Word.zero(16n)}}}}})) :
    {Bool.or(_, U32.is_ge(c, 57344)) == True{} : Bool}
  {==}

def view2(c: U32, text: String) -> Type:
  @large:{U32.is_lt(c, 128) == False{} : Bool} -> first2(U32.div(c, 64), text) & {L.is_unicode(c) == True{} : Bool}

def fixed2(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool, +b8: Bool, +b9: Bool, +b10: Bool, +text: String) ->
    view2(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, Word.zero(21n)}}}}}}}}}}}}, text):
  %Equal.sym(U32, U32.div(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, Word.zero(21n)}}}}}}}}}}}}, 64),
    U32{WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, Word.zero(27n)}}}}}}, D.div6(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, Word.zero(21n)}}}}}}}}}}})) :
    @large:{U32.is_lt(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, Word.zero(21n)}}}}}}}}}}}}, 128) == False{} : Bool} -> first2(_, text) & {L.is_unicode(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, Word.zero(21n)}}}}}}}}}}}}) == True{} : Bool}
  large =>
    (tag2(b6, b7, b8, b9, b10, text,
        H.aligned(7n, 25n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WNil{}}}}}}}}, WCon{b7, WCon{b8, WCon{b9, WCon{b10, Word.zero(21n)}}}}, WCon{True{}, Word.zero(24n)}, False{}, large)),
      unicode2(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WNil{}}}}}}}}}}}}))

def start2(+c: U32, +text: String, small: {U32.is_lt(c, 2048) == True{} : Bool}) -> view2(c, text):
  match c:
    case U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, t}}}}}}}}}}}}:
      %Equal.sym(Word(21n), t, Word.zero(21n), H.cap(11n, 20n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WNil{}}}}}}}}}}}}, t, small)) :
        view2(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, _}}}}}}}}}}}}, text)
      fixed2(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, text)

def view3(c: U32, text: String) -> Type:
  first3(U32.div(c, 4096), text)

def fixed3(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool, +b8: Bool, +b9: Bool, +b10: Bool, +b11: Bool, +b12: Bool, +b13: Bool, +b14: Bool, +b15: Bool, +text: String) ->
    view3(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, Word.zero(16n)}}}}}}}}}}}}}}}}}, text):
  %Equal.sym(U32, U32.div(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, Word.zero(16n)}}}}}}}}}}}}}}}}}, 4096),
    U32{WCon{b12, WCon{b13, WCon{b14, WCon{b15, Word.zero(28n)}}}}}, D.div12(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, Word.zero(16n)}}}}}}}}}}}}}}}})) :
    first3(_, text)
  tag3(b12, b13, b14, b15, text)

def start3(+c: U32, +text: String, small: {U32.is_lt(c, 65536) == True{} : Bool}) -> view3(c, text):
  match c:
    case U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, t}}}}}}}}}}}}}}}}}:
      %Equal.sym(Word(16n), t, Word.zero(16n), H.cap(16n, 15n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WNil{}}}}}}}}}}}}}}}}}, t, small)) :
        view3(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, _}}}}}}}}}}}}}}}}}, text)
      fixed3(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, text)

def view4(c: U32, text: String) -> Type:
  @small:{U32.is_lt(c, 1114112) == True{} : Bool} -> first4(U32.div(c, 262144), text)

def fixed4(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool, +b8: Bool, +b9: Bool, +b10: Bool, +b11: Bool, +b12: Bool, +b13: Bool, +b14: Bool, +b15: Bool, +b16: Bool, +b17: Bool, +b18: Bool, +b19: Bool, +b20: Bool, +text: String) ->
    view4(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, Word.zero(11n)}}}}}}}}}}}}}}}}}}}}}}, text):
  %Equal.sym(U32, U32.div(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, Word.zero(11n)}}}}}}}}}}}}}}}}}}}}}}, 262144),
    U32{WCon{b18, WCon{b19, WCon{b20, Word.zero(29n)}}}}, D.div18(WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, Word.zero(11n)}}}}}}}}}}}}}}}}}}}}})) :
    @small:{U32.is_lt(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, Word.zero(11n)}}}}}}}}}}}}}}}}}}}}}}, 1114112) == True{} : Bool} -> first4(_, text)
  small =>
    tag4(b18, b19, b20, b16, b17, text,
      H.aligned(16n, 16n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WNil{}}}}}}}}}}}}}}}}},
        WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, Word.zero(11n)}}}}}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(11n)}}}}}, True{}, small))

def start4(+c: U32, +text: String, small: {U32.is_lt(c, 1114112) == True{} : Bool}) -> view4(c, text):
  match c:
    case U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, t}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Word(11n), t, Word.zero(11n), H.upper(21n, 11n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WNil{}}}}}}}}}}}}}}}}}}}}}},
        WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}, t,
        H.le_of_lt(U32.cmp(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, t}}}}}}}}}}}}}}}}}}}}}}, 1114112), small))) :
        view4(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, _}}}}}}}}}}}}}}}}}}}}}}, text)
      fixed4(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, text)
