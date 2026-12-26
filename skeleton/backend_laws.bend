# Private transport. These properties concern the actual Bend codec,
# not whether another process sends the intended data.
import Base
import ./backend.bend as D

def decode(bytes: D.Row()) -> D.Row():
  match bytes:
    case a <> b <> c <> d <> rest:
      D.word(a, b, c, d) <> decode(rest)
    case _:
      Nil{}

law word_round_trip:
  for +x: U32
  for +rest: D.Row()
  {decode(D.put(x, rest)) == x <> decode(rest) : D.Row()}

law payload_round_trip:
  for +xs: D.Row()
  {decode(D.pack(xs)) == xs : D.Row()}

law payload_length:
  for +xs: D.Row()
  {List.length(&2, U32, D.pack(xs)) == Nat.mul(List.length(&2, U32, xs), 4n) : Nat}

law payload_order:
  for +xs: D.Row()
  for +ys: D.Row()
  {D.pack(List.append(&2, U32, xs, ys)) == List.append(&2, U32, D.pack(xs), D.pack(ys)) : D.Row()}

law worker_payload_is_unpacked:
  for +xs: D.Row()
  {D.unpack(D.pack(xs), List.length(&2, U32, xs), Nil{}) == IO.pure(D.Reply(), Done{xs}) : IO(D.Reply())}
