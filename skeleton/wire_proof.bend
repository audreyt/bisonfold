import Base
import ./wire.bend as W
import ./wire_laws.bend as L
import ./wproof_bits.bend as X
import ./wproof_chunks.bend as C
import ./wproof_lead.bend as H
import 0x922883dfb92864314351fac0bbd64a8f/bool.bend as B

def add_succ(n: Nat, -m: Nat) -> {Nat.add(n, 1n+m) == 1n+Nat.add(n, m) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %add_succ(p, m) : {1n+Nat.add(p, 1n+m) == 1n+_ : Nat}
      {==}

def eq_refl(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      eq_refl(p)

def le_refl(n: Nat) -> {Nat.is_le(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      le_refl(p)

def eq_nat(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      Empty.absurd({0n == 1n+y : Nat}, B.false_ne_true()(h))
    case 1n+x 0n:
      Empty.absurd({1n+x == 0n : Nat}, B.false_ne_true()(h))
    case 1n+x 1n+y:
      %eq_nat(x, y, h) : {1n+x == 1n+_ : Nat}
      {==}

# The reverse accumulator holds the whole prefix, even at a packet boundary.
def L.reverse_is_append(xs, ys, zs):
  match xs:
    case Nil{}:
      {==}
    case h <> t:
      L.reverse_is_append(t, h <> ys, zs)

def L.body_keeps_all_bytes(bytes, left, read):
  match bytes left:
    case Nil{} 0n:
      L.reverse_is_append(read, Nil{}, Nil{})
    case Nil{} 1n+n:
      {==}
    case b <> rest 0n:
      L.reverse_is_append(read, Nil{}, b <> rest)
    case b <> rest 1n+n:
      L.body_keeps_all_bytes(rest, n, b <> read)

def L.head_keeps_all_bytes(bytes, left, read):
  match bytes left:
    case Nil{} 0n:
      L.reverse_is_append(read, Nil{}, Nil{})
    case Nil{} 1n+n:
      {==}
    case b <> rest 0n:
      L.reverse_is_append(read, Nil{}, b <> rest)
    case b <> rest 1n+n:
      L.head_keeps_all_bytes(rest, W.left_after(1n+n, b), b <> read)

def L.body_has_its_length(bytes, left, read):
  match bytes left:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+n:
      {==}
    case b <> rest 0n:
      {==}
    case b <> rest 1n+n:
      %add_succ(n, List.length(&2, U32, read)) : {L.part_length(W.in_body(rest, n, b <> read)) == _ : Nat}
      L.body_has_its_length(rest, n, b <> read)

def body_done(bytes: List<&2, U32>, -read: List<&2, U32>) ->
    {W.in_body(bytes, 0n, read) == W.Whole{read, bytes} : W.Flow}:
  match bytes:
    case Nil{}:
      {==}
    case _ <> _:
      {==}

def head_done(bytes: List<&2, U32>, -read: List<&2, U32>) ->
    {W.in_head(bytes, 0n, read) == W.Whole{read, bytes} : W.Flow}:
  match bytes:
    case Nil{}:
      {==}
    case _ <> _:
      {==}

def L.packets_do_not_matter_to_the_body(one, two, left, read):
  match one left:
    case Nil{} 0n:
      body_done(two, read)
    case Nil{} 1n+n:
      {==}
    case b <> rest 0n:
      {==}
    case b <> rest 1n+n:
      L.packets_do_not_matter_to_the_body(rest, two, n, b <> read)

def L.packets_do_not_matter_to_the_head(one, two, left, read):
  match one left:
    case Nil{} 0n:
      head_done(two, read)
    case Nil{} 1n+n:
      {==}
    case b <> rest 0n:
      {==}
    case b <> rest 1n+n:
      L.packets_do_not_matter_to_the_head(rest, two, W.left_after(1n+n, b), b <> read)

def L.text_reversed_twice(a, b, c):
  match a:
    case SNil{}:
      {==}
    case SCon{h, t}:
      L.text_reversed_twice(t, SCon{h, b}, c)

def L.text_and_nothing(a):
  match a:
    case SNil{}:
      {==}
    case SCon{h, t}:
      %L.text_and_nothing(t) : {String.append(SCon{h, t}, "") == SCon{h, _} : String}
      {==}

def reverse_twice(+s: String) -> {String.reverse(String.reverse(s)) == s : String}:
  %L.text_and_nothing(s) : {String.reverse(String.reverse(s)) == _ : String}
  L.text_reversed_twice(s, "", "")

# A Read branch exposes both the checked bound and the exact length.
def read_bound(small: Bool, +m: Nat, +n: Nat, +limit: Nat,
    check: {Nat.is_le(m, limit) == small : Bool},
    got: {L.reads(W.read_if(small, m), n) == True{} : Bool}) ->
    {Bool.and(Nat.is_eq(m, n), Nat.is_le(n, limit)) == True{} : Bool}:
  match small:
    case False{}:
      Empty.absurd({Bool.and(Nat.is_eq(m, n), Nat.is_le(n, limit)) == True{} : Bool}, B.false_ne_true()(got))
    case True{}:
      %eq_nat(m, n, got) : {Bool.and(Nat.is_eq(m, _), Nat.is_le(_, limit)) == True{} : Bool}
      B.and_eq_true(Nat.is_eq(m, m), Nat.is_le(m, limit), eq_refl(m), check)

def L.only_asking_reads(route, length, chunked, limit, n, read):
  match route length chunked:
    case W.Ask{} Some{m} False{}:
      read_bound(Nat.is_le(m, limit), m, n, limit, {==}, read)
    case W.Ask{} Some{_} True{}:
      read
    case W.Ask{} None{} False{}:
      read
    case W.Ask{} None{} True{}:
      read
    case W.Health{} _ _:
      read
    case W.Models{} _ _:
      read
    case W.Nowhere{} _ _:
      read

def ask_branch(post: Bool, health: Bool, models: Bool,
    ask: {L.is_ask(Bool.pick(W.Route, post, W.Ask{}, Bool.pick(W.Route, health, W.Health{}, Bool.pick(W.Route, models, W.Models{}, W.Nowhere{})))) == True{} : Bool}) ->
    {post == True{} : Bool}:
  match post health models:
    case True{} _ _:
      {==}
    case False{} True{} _:
      ask
    case False{} False{} True{}:
      ask
    case False{} False{} False{}:
      ask

def L.asking_is_a_post_to_one_path(method, path, ask):
  ask_branch(Bool.and(String.eq(method, "POST"), String.eq(path, "/v1/systemone")),
    Bool.and(String.eq(method, "GET"), String.eq(path, "/health")),
    Bool.and(String.eq(method, "GET"), String.eq(path, "/v1/models")), ask)

# Consume one character of fuel for each blank removed.
def trim_cons(blank: Bool, +n: Nat, +c: U32, +t: String,
    eq: {W.is_blank(c) == blank : Bool},
    ih: {W.first_is_blank(W.trim_left(n, W.first_is_blank(t), t)) == False{} : Bool}) ->
    {W.first_is_blank(W.trim_left(1n+n, blank, SCon{Chr{c}, t})) == False{} : Bool}:
  match blank:
    case False{}:
      eq
    case True{}:
      ih

def L.no_blank_at_the_start(fuel, text, enough):
  match fuel text:
    case 0n SNil{}:
      {==}
    case 0n SCon{Chr{c}, t}:
      Empty.absurd({W.is_blank(c) == False{} : Bool}, B.false_ne_true()(enough))
    case 1n+n SNil{}:
      {==}
    case 1n+n SCon{Chr{c}, t}:
      trim_cons(W.is_blank(c), n, c, t, {==}, L.no_blank_at_the_start(n, t, enough))

def L.nothing_to_trim_at_the_start(fuel, text, solid):
  match fuel:
    case 0n:
      {==}
    case 1n+n:
      %Equal.sym(Bool, W.first_is_blank(text), False{}, solid) : {W.trim_left(1n+n, _, text) == text : String}
      {==}

def front(+t: String) -> String:
  W.trim_left(String.length(t), W.first_is_blank(t), t)

def L.no_blank_at_the_end(text):
  +back = String.reverse(front(text))
  %Equal.sym(String, String.reverse(String.reverse(front(back))), front(back), reverse_twice(front(back))) : {W.first_is_blank(_) == False{} : Bool}
  L.no_blank_at_the_start(String.length(back), back, le_refl(String.length(back)))

def L.solid_text_is_kept(text, start, end):
  %Equal.sym(String, front(text), text, L.nothing_to_trim_at_the_start(String.length(text), text, start)) :
    {String.reverse(front(String.reverse(_))) == text : String}
  %Equal.sym(String, front(String.reverse(text)), String.reverse(text),
    L.nothing_to_trim_at_the_start(String.length(String.reverse(text)), String.reverse(text), end)) :
    {String.reverse(_) == text : String}
  reverse_twice(text)

# A CR and an LF differ already in bit zero. The higher bits can only
# decide the comparison sooner; they cannot make the bytes equal.
def high(a: U32) -> Word(31n):
  match a:
    case U32{WCon{_, t}}:
      t

def different_low_bit(c: Cmp, bit: Bool) ->
    {Cmp.is_eq(Word.cmp.fin(bit, Bool.not(bit), c)) == False{} : Bool}:
  match c bit:
    case LT{} _:
      {==}
    case EQ{} True{}:
      {==}
    case EQ{} False{}:
      {==}
    case GT{} _:
      {==}

def cr_excludes_lf(+a: U32, -br: Bool) ->
    {Bool.and(U32.is_eq(a, 13), Bool.and(U32.is_eq(a, 10), br)) == False{} : Bool}:
  match a:
    case U32{WCon{False{}, t}}:
      %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(31n, t, high(13)))), False{},
        different_low_bit(Word.cmp(31n, t, high(13)), False{})) :
        {Bool.and(_, Bool.and(U32.is_eq(U32{WCon{False{}, t}}, 10), br)) == False{} : Bool}
      {==}
    case U32{WCon{True{}, t}}:
      %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(31n, t, high(10)))), False{},
        different_low_bit(Word.cmp(31n, t, high(10)), True{})) :
        {Bool.and(U32.is_eq(U32{WCon{True{}, t}}, 13), Bool.and(_, br)) == False{} : Bool}
      B.and_false(U32.is_eq(U32{WCon{True{}, t}}, 13))

# cr describes the newest byte; p, q, r describe CRLF pairs ending
# at the newest, second newest and third newest byte respectively.
def remaining(cr: Bool, p: Bool, q: Bool, r: Bool) -> Nat:
  Bool.pick(Nat, cr, Bool.pick(Nat, q, 1n, 3n),
    Bool.pick(Nat, p, Bool.pick(Nat, r, 0n, 2n), 4n))

def transition(+cr: Bool, +p: Bool, +q: Bool, +r: Bool, +nr: Bool, +nl: Bool) -> Nat:
  +left = remaining(cr, p, q, r)
  Bool.pick(Nat, nr, Bool.pick(Nat, Nat.is_eq(left, 2n), 1n, 3n),
    Bool.pick(Nat, nl, Bool.pick(Nat, Nat.is_eq(left, 3n), 2n, Bool.pick(Nat, Nat.is_eq(left, 1n), 0n, 4n)), 4n))

def step_count(+cr: Bool, +p: Bool, +q: Bool, +r: Bool, +nr: Bool, +nl: Bool,
    disjoint: {Bool.and(cr, p) == False{} : Bool},
    going: {Nat.is_lt(0n, remaining(cr, p, q, r)) == True{} : Bool}) ->
    {transition(cr, p, q, r, nr, nl) == remaining(nr, Bool.and(nl, cr), p, q) : Nat}:
  match cr p q r nr nl:
    case True{} True{} _ _ _ _:
      Empty.absurd({transition(True{}, True{}, q, r, nr, nl) == remaining(nr, Bool.and(nl, True{}), True{}, q) : Nat}, B.true_ne_false()(disjoint))
    case True{} False{} True{} _ True{} _:
      {==}
    case True{} False{} True{} _ False{} True{}:
      {==}
    case True{} False{} True{} _ False{} False{}:
      {==}
    case True{} False{} False{} _ True{} _:
      {==}
    case True{} False{} False{} _ False{} True{}:
      {==}
    case True{} False{} False{} _ False{} False{}:
      {==}
    case False{} True{} _ True{} _ _:
      Empty.absurd({transition(False{}, True{}, q, True{}, nr, nl) == remaining(nr, Bool.and(nl, False{}), True{}, q) : Nat}, B.false_ne_true()(going))
    case False{} True{} _ False{} True{} _:
      {==}
    case False{} True{} _ False{} False{} True{}:
      {==}
    case False{} True{} _ False{} False{} False{}:
      {==}
    case False{} False{} _ _ True{} _:
      {==}
    case False{} False{} _ _ False{} True{}:
      {==}
    case False{} False{} _ _ False{} False{}:
      {==}

def L.the_count_is_exact(read, b, going):
  match read:
    case Nil{}:
      %B.and_false(U32.is_eq(b, 10)) : {W.left_after(4n, b) == remaining(U32.is_eq(b, 13), _, False{}, False{}) : Nat}
      step_count(False{}, False{}, False{}, False{}, U32.is_eq(b, 13), U32.is_eq(b, 10), {==}, going)
    case a <> Nil{}:
      step_count(U32.is_eq(a, 13), False{}, False{}, False{}, U32.is_eq(b, 13), U32.is_eq(b, 10), B.and_false(U32.is_eq(a, 13)), going)
    case a <> x <> Nil{}:
      step_count(U32.is_eq(a, 13), Bool.and(U32.is_eq(a, 10), U32.is_eq(x, 13)), False{}, False{},
        U32.is_eq(b, 13), U32.is_eq(b, 10), cr_excludes_lf(a, U32.is_eq(x, 13)), going)
    case a <> x <> y <> Nil{}:
      step_count(U32.is_eq(a, 13), Bool.and(U32.is_eq(a, 10), U32.is_eq(x, 13)),
        Bool.and(U32.is_eq(x, 10), U32.is_eq(y, 13)), False{},
        U32.is_eq(b, 13), U32.is_eq(b, 10), cr_excludes_lf(a, U32.is_eq(x, 13)), going)
    case a <> x <> y <> z <> _:
      step_count(U32.is_eq(a, 13), Bool.and(U32.is_eq(a, 10), U32.is_eq(x, 13)),
        Bool.and(U32.is_eq(x, 10), U32.is_eq(y, 13)), Bool.and(U32.is_eq(y, 10), U32.is_eq(z, 13)),
        U32.is_eq(b, 13), U32.is_eq(b, 10), cr_excludes_lf(a, U32.is_eq(x, 13)), going)

def just_ended(+read: List<&2, U32>, -rest: List<&2, U32>,
    count: {0n == L.left_of(read) : Nat}, not_yet: {L.no_end_before(read) == True{} : Bool}) ->
    {L.ends_right(W.Whole{read, rest}) == True{} : Bool}:
  match read:
    case Nil{}:
      Equal.cong(Nat, Bool, x => Nat.is_lt(0n, x), 0n, 4n, count)
    case a <> t:
      %count : {Bool.and(Nat.is_eq(_, 0n), L.no_end(t)) == True{} : Bool}
      not_yet

def no_end_yet(+read: List<&2, U32>, -n: Nat, count: {1n+n == L.left_of(read) : Nat},
    not_yet: {L.no_end_before(read) == True{} : Bool}) -> {L.no_end(read) == True{} : Bool}:
  match read:
    case Nil{}:
      {==}
    case a <> t:
      %count : {Bool.and(Nat.is_lt(0n, _), L.no_end(t)) == True{} : Bool}
      not_yet

def next_count(+read: List<&2, U32>, +b: U32, +n: Nat, +count: {1n+n == L.left_of(read) : Nat}) ->
    {W.left_after(1n+n, b) == L.left_of(b <> read) : Nat}:
  %Equal.sym(Nat, 1n+n, L.left_of(read), count) : {W.left_after(_, b) == L.left_of(b <> read) : Nat}
  L.the_count_is_exact(read, b, Equal.cong(Nat, Bool, x => Nat.is_lt(0n, x), L.left_of(read), 1n+n,
    Equal.sym(Nat, 1n+n, L.left_of(read), count)))

def L.the_head_ends_at_the_first_blank_line_from(bytes, left, read, count, not_yet):
  match bytes left:
    case Nil{} 0n:
      just_ended(read, Nil{}, count, not_yet)
    case b <> rest 0n:
      just_ended(read, b <> rest, count, not_yet)
    case Nil{} 1n+n:
      +h = count
      B.and_eq_true(Nat.is_eq(1n+n, L.left_of(read)), L.no_end(read),
        Equal.trans(Bool, Nat.is_eq(1n+n, L.left_of(read)), Nat.is_eq(L.left_of(read), L.left_of(read)), True{},
          Equal.cong(Nat, Bool, x => Nat.is_eq(x, L.left_of(read)), 1n+n, L.left_of(read), h), eq_refl(L.left_of(read))),
        no_end_yet(read, n, h, not_yet))
    case b <> rest 1n+n:
      +h = count
      L.the_head_ends_at_the_first_blank_line_from(rest, W.left_after(1n+n, b), b <> read,
        next_count(read, b, n, h), no_end_yet(read, n, h, not_yet))

def L.the_head_ends_at_the_first_blank_line(bytes):
  L.the_head_ends_at_the_first_blank_line_from(bytes, 4n, Nil{}, {==}, {==})

# Move the code point's byte count out of the running accumulator.
def add_width(w: Nat, +m: Nat, -n: Nat) ->
    {Nat.add(m, Nat.add(w, n)) == Nat.add(Nat.add(w, m), n) : Nat}:
  match w:
    case 0n:
      {==}
    case 1n+p:
      %add_width(p, m, n) : {Nat.add(m, 1n+Nat.add(p, n)) == 1n+_ : Nat}
      add_succ(m, Nat.add(p, n))

def width_length(a: Bool, b: Bool, d: Bool, -c: U32, -t: List<&2, U32>) ->
    {Nat.add(Bool.pick(Nat, a, 1n, Bool.pick(Nat, b, 2n, Bool.pick(Nat, d, 3n, 4n))), List.length(&2, U32, t)) ==
      List.length(&2, U32, L.utf8_as(a, b, d, c, t)) : Nat}:
  match a b d:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def L.size_counts_bytes(text, n):
  match text:
    case SNil{}:
      {==}
    case SCon{Chr{c}, t}:
      %width_length(U32.is_lt(c, 128), U32.is_lt(c, 2048), U32.is_lt(c, 65536), c, L.utf8(t)) :
        {W.size(t, Nat.add(W.width(c), n)) == Nat.add(_, n) : Nat}
      %add_width(W.width(c), List.length(&2, U32, L.utf8(t)), n) :
        {W.size(t, Nat.add(W.width(c), n)) == _ : Nat}
      L.size_counts_bytes(t, Nat.add(W.width(c), n))

def pick_true(-a: W.Text, -b: W.Text, -ok: Bool, h: {ok == True{} : Bool}) ->
    {Bool.pick(W.Text, ok, a, b) == a : W.Text}:
  %Equal.sym(Bool, ok, True{}, h) : {Bool.pick(W.Text, _, a, b) == a : W.Text}
  {==}

def L.one_byte_is_read(c, text, small):
  pick_true(L.read_so_far(SCon{Chr{c}, text}),
    Bool.pick(W.Text, U32.is_lt(c, 194), W.NotText{},
      Bool.pick(W.Text, U32.is_lt(c, 224), W.Reading{1n, (c - 192 : U32), 128, text},
        Bool.pick(W.Text, U32.is_lt(c, 240), W.Reading{2n, (c - 224 : U32), 2048, text},
          Bool.pick(W.Text, U32.is_lt(c, 245), W.Reading{3n, (c - 240 : U32), 65536, text}, W.NotText{})))),
    U32.is_lt(c, 128), small)

# Recover the final six bits, then discharge both scalar checks.
def finish(+c: U32, +minimum: U32, +text: String, +t: W.Text,
    prefix: {t == W.Reading{1n, U32.div(c, 64), minimum, text} : W.Text},
    large: {U32.is_lt(c, minimum) == False{} : Bool}, unicode: {L.is_unicode(c) == True{} : Bool}) ->
    {W.byte(t, U32.add(128, U32.mod(c, 64))) == L.read_so_far(SCon{Chr{c}, text}) : W.Text}:
  %Equal.sym(W.Text, t, W.Reading{1n, U32.div(c, 64), minimum, text}, prefix) :
    {W.byte(_, U32.add(128, U32.mod(c, 64))) == L.read_so_far(SCon{Chr{c}, text}) : W.Text}
  %Equal.sym(W.Text, W.byte(W.Reading{1n, U32.div(c, 64), minimum, text}, U32.add(128, U32.mod(c, 64))),
    W.follow(True{}, 0n, c, minimum, text), C.resume(c, 0n, minimum, text)) :
    {_ == L.read_so_far(SCon{Chr{c}, text}) : W.Text}
  %Equal.sym(Bool, W.is_scalar(c, minimum), True{},
    B.and_eq_true(U32.is_ge(c, minimum), L.is_unicode(c), X.ge_of_lt(U32.cmp(c, minimum), large), unicode)) :
    {W.last_byte(_, c, text) == L.read_so_far(SCon{Chr{c}, text}) : W.Text}
  {==}

def penultimate(+c: U32, +minimum: U32, +text: String, +t: W.Text,
    prefix: {t == W.Reading{2n, U32.div(c, 4096), minimum, text} : W.Text}) ->
    {W.byte(t, U32.add(128, U32.mod(U32.div(c, 64), 64))) == W.Reading{1n, U32.div(c, 64), minimum, text} : W.Text}:
  %Equal.sym(W.Text, t, W.Reading{2n, U32.div(c, 4096), minimum, text}, prefix) :
    {W.byte(_, U32.add(128, U32.mod(U32.div(c, 64), 64))) == W.Reading{1n, U32.div(c, 64), minimum, text} : W.Text}
  %Equal.sym(U32, U32.div(c, 4096), U32.div(U32.div(c, 64), 64), C.div12(c)) :
    {W.byte(W.Reading{2n, _, minimum, text}, U32.add(128, U32.mod(U32.div(c, 64), 64))) ==
      W.Reading{1n, U32.div(c, 64), minimum, text} : W.Text}
  C.resume(U32.div(c, 64), 1n, minimum, text)

def second_of_four(+c: U32, +text: String, +small: {U32.is_lt(c, 1114112) == True{} : Bool}) ->
    {W.byte(W.lead(U32.add(240, U32.div(c, 262144)), text), U32.add(128, U32.mod(U32.div(c, 4096), 64))) ==
      W.Reading{2n, U32.div(c, 4096), 65536, text} : W.Text}:
  %Equal.sym(W.Text, W.lead(U32.add(240, U32.div(c, 262144)), text),
    W.Reading{3n, U32.div(c, 262144), 65536, text}, H.start4(c, text, small)(small)) :
    {W.byte(_, U32.add(128, U32.mod(U32.div(c, 4096), 64))) == W.Reading{2n, U32.div(c, 4096), 65536, text} : W.Text}
  %Equal.sym(U32, U32.div(c, 262144), U32.div(U32.div(c, 4096), 64), C.div18(c)) :
    {W.byte(W.Reading{3n, _, 65536, text}, U32.add(128, U32.mod(U32.div(c, 4096), 64))) ==
      W.Reading{2n, U32.div(c, 4096), 65536, text} : W.Text}
  C.resume(U32.div(c, 4096), 2n, 65536, text)

def finish_two(+c: U32, +text: String, lo: {U32.is_lt(c, 128) == False{} : Bool},
    facts: H.first2(U32.div(c, 64), text) & {L.is_unicode(c) == True{} : Bool}) ->
    {W.byte(W.lead(U32.add(192, U32.div(c, 64)), text), U32.add(128, U32.mod(c, 64))) ==
      L.read_so_far(SCon{Chr{c}, text}) : W.Text}:
  (prefix, unicode) = facts
  finish(c, 128, text, W.lead(U32.add(192, U32.div(c, 64)), text), prefix, lo, unicode)

def L.two_bytes_are_read(c, text, large, small):
  +lo = large
  finish_two(c, text, lo, H.start2(c, text, small)(lo))

def L.three_bytes_are_read(c, text, large, small, unicode):
  +first = W.lead(U32.add(224, U32.div(c, 4096)), text)
  +second = W.byte(first, U32.add(128, U32.mod(U32.div(c, 64), 64)))
  finish(c, 2048, text, second, penultimate(c, 2048, text, first, H.start3(c, text, small)), large, unicode)

def L.four_bytes_are_read(c, text, large, unicode):
  +u = unicode
  small = B.eq_true_of_and_left(U32.is_lt(c, 1114112), Bool.or(U32.is_lt(c, 55296), U32.is_ge(c, 57344)), u)
  +first = W.lead(U32.add(240, U32.div(c, 262144)), text)
  +second = W.byte(first, U32.add(128, U32.mod(U32.div(c, 4096), 64)))
  +third = W.byte(second, U32.add(128, U32.mod(U32.div(c, 64), 64)))
  finish(c, 65536, text, third, penultimate(c, 65536, text, second, second_of_four(c, text, small)), large, u)

# The suffix is arbitrary: reading one encoding consumes just that character.
def read_one(a: Bool, b: Bool, d: Bool, +c: U32, +before: String, -rest: List<&2, U32>,
    e1: {U32.is_lt(c, 128) == a : Bool}, e2: {U32.is_lt(c, 2048) == b : Bool},
    e3: {U32.is_lt(c, 65536) == d : Bool}, unicode: {L.is_unicode(c) == True{} : Bool}) ->
    {W.read_text(L.utf8_as(a, b, d, c, rest), L.read_so_far(before)) ==
      W.read_text(rest, L.read_so_far(SCon{Chr{c}, before})) : W.Text}:
  match a b d:
    case True{} _ _:
      Equal.cong(W.Text, W.Text, s => W.read_text(rest, s), W.byte(L.read_so_far(before), c),
        L.read_so_far(SCon{Chr{c}, before}), L.one_byte_is_read(c, before, e1))
    case False{} True{} _:
      Equal.cong(W.Text, W.Text, s => W.read_text(rest, s),
        W.byte(W.byte(L.read_so_far(before), (192 + c / 64 : U32)), (128 + c % 64 : U32)),
        L.read_so_far(SCon{Chr{c}, before}), L.two_bytes_are_read(c, before, e1, e2))
    case False{} False{} True{}:
      Equal.cong(W.Text, W.Text, s => W.read_text(rest, s),
        W.byte(W.byte(W.byte(L.read_so_far(before), (224 + c / 4096 : U32)), (128 + (c / 64) % 64 : U32)), (128 + c % 64 : U32)),
        L.read_so_far(SCon{Chr{c}, before}), L.three_bytes_are_read(c, before, e2, e3, unicode))
    case False{} False{} False{}:
      Equal.cong(W.Text, W.Text, s => W.read_text(rest, s),
        W.byte(W.byte(W.byte(W.byte(L.read_so_far(before), (240 + c / 262144 : U32)), (128 + (c / 4096) % 64 : U32)),
          (128 + (c / 64) % 64 : U32)), (128 + c % 64 : U32)),
        L.read_so_far(SCon{Chr{c}, before}), L.four_bytes_are_read(c, before, e3, unicode))

def L.text_is_read_after_any_other(text, before, unicode):
  match text:
    case SNil{}:
      {==}
    case SCon{Chr{c}, t}:
      +u = unicode
      Equal.trans(W.Text, W.read_text(L.utf8_one(c, L.utf8(t)), L.read_so_far(before)),
        W.read_text(L.utf8(t), L.read_so_far(SCon{Chr{c}, before})), L.read_so_far(String.reverse.go(t, SCon{Chr{c}, before})),
        read_one(U32.is_lt(c, 128), U32.is_lt(c, 2048), U32.is_lt(c, 65536), c, before, L.utf8(t),
          {==}, {==}, {==}, B.eq_true_of_and_left(L.is_unicode(c), L.all_unicode(t), u)),
        L.text_is_read_after_any_other(t, SCon{Chr{c}, before}, B.eq_true_of_and_right(L.is_unicode(c), L.all_unicode(t), u)))

def L.text_comes_back(text, unicode):
  %Equal.sym(W.Text, W.read_text(L.utf8(text), L.read_so_far("")), L.read_so_far(String.reverse(text)),
    L.text_is_read_after_any_other(text, "", unicode)) :
    {W.text_end(_) == Some{text} : Maybe<&2, String>}
  %reverse_twice(text) : {Some{String.reverse(String.reverse(text))} == Some{_} : Maybe<&2, String>}
  {==}
