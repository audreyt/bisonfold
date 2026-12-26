import Base
import ./wire.bend as W

# The launcher passes connected, unnamed streams, never addresses. Each call
# borrows one File until the whole reply arrives. No other call can read it.
# Request: opcode, payload byte count, words then UTF-8 (including any NUL).
# Reply: word count and words, or 0xffffffff for a failed operation. All
# words are little-endian. A broken stream is fatal: never reuse a partial
# reply, or let the two sides disagree about which keys are remembered.

def Row() -> Data:
  List<&2, U32>

def Reply() -> Type:
  Result<&1, &1, U32 & String, Row()>

def put(+x: U32, rest: Row()) -> Row():
  U32.and(x, 255) <> U32.and(U32.shrn(x, 8n), 255) <> U32.and(U32.shrn(x, 16n), 255) <> U32.shrn(x, 24n) <> rest

def pack(xs: Row()) -> Row():
  match xs:
    case Nil{}:
      Nil{}
    case x <> rest:
      put(x, pack(rest))

def word(a: U32, b: U32, c: U32, d: U32) -> U32:
  (a + 256 * (b + 256 * (c + 256 * d)) : U32)

def unpack(bytes: Row(), left: Nat, acc: Row()) -> IO(Reply()):
  match bytes left:
    case Nil{} 0n:
      IO.pure(Reply(), Done{List.reverse(&2, U32, acc)})
    case a <> b <> c <> d <> rest 1n+more:
      unpack(rest, more, word(a, b, c, d) <> acc)
    case _ _:
      IO.die(Reply(), 1, "bison: truncated worker reply")

def give(+pool: Chan(File), file: File) -> IO(Unit):
  do IO<Unit>:
    Result<&1, &1, File, Unit> <- Chan.send(File, pool, file)
    return Unit{}

def attach(pool: Chan(File), path: String) -> IO(Unit):
  do IO<Unit>:
    file : File <- IO.try(File, File.open(path, "r+"))
    give(pool, file)

def read_back(got: File & Result<&1, &1, U32 & String, Row()>, pool: Chan(File), count: Nat) -> IO(Reply()):
  match got:
    case (file, result):
      do IO<Reply()>:
        bytes : Row() <- IO.pass(Row(), result)
        answer : Reply() <- unpack(bytes, count, Nil{})
        give(pool, file)
        return answer

def receive(ok: Bool, failed: Bool, +count: U32, file: File, pool: Chan(File)) -> IO(Reply()):
  match ok failed:
    case False{} True{}:
      do IO<Reply()>:
        give(pool, file)
        return Fail{(1, "worker operation failed")}
    case False{} False{}:
      IO.die(Reply(), 1, "bison: oversized worker reply")
    case True{} _:
      do IO<Reply()>:
        got : File & Result<&1, &1, U32 & String, Row()> <- File.read_bytes(file, (count * 4 : U32))
        read_back(got, pool, U32.to_nat(count))

def header(got: File & Result<&1, &1, U32 & String, Row()>, pool: Chan(File)) -> IO(Reply()):
  match got:
    case (file, Done{a <> b <> c <> d <> Nil{}}):
      +count = word(a, b, c, d)
      receive(U32.is_le(count, 16777216), U32.is_eq(count, 4294967295), count, file, pool)
    case _:
      IO.die(Reply(), 1, "bison: lost worker stream")

def written(sent: File & Result<&1, &1, U32 & String, Unit>) -> IO(File):
  match sent:
    case (file, Done{_}):
      IO.pure(File, file)
    case (_, Fail{_}):
      IO.die(File, 1, "bison: cannot write to worker")

def write_text(file: File, text: String) -> IO(File):
  match text:
    case SNil{}:
      IO.pure(File, file)
    case SCon{c, rest}:
      do IO<File>:
        sent : File & Result<&1, &1, U32 & String, Unit> <- File.write(file, SCon{c, rest})
        written(sent)

def exchange(pool: Chan(File), file: File, bytes: Row(), text: String) -> IO(Reply()):
  do IO<Reply()>:
    sent : File & Result<&1, &1, U32 & String, Unit> <- File.write_bytes(file, bytes)
    next : File <- written(sent)
    ready : File <- write_text(next, text)
    got : File & Result<&1, &1, U32 & String, Row()> <- File.read_bytes(ready, 4)
    header(got, pool)

def in_time(result: Maybe<&1, Reply()>) -> IO(Reply()):
  match result:
    case Some{answer}:
      IO.pure(Reply(), answer)
    case None{}:
      IO.die(Reply(), 1, "bison: worker timed out")

def with_file(got: Poll<&1, &1, Maybe<&1, File>, Unit>, pool: Chan(File), bytes: Row(), text: String, ms: U32) -> IO(Reply()):
  match got:
    case Ready{Some{file}}:
      do IO<Reply()>:
        result : Maybe<&1, Reply()> <- IO.within(Reply(), ms, exchange(pool, file, bytes, text))
        in_time(result)
    case _:
      IO.pure(Reply(), Fail{(1, "worker unavailable")})

def send(ok: Bool, +pool: Chan(File), bytes: Row(), text: String, ms: U32) -> IO(Reply()):
  match ok:
    case False{}:
      IO.pure(Reply(), Fail{(1, "worker request too large")})
    case True{}:
      do IO<Reply()>:
        got : Poll<&1, &1, Maybe<&1, File>, Unit> <- Chan.try_recv(File, pool, 60000)
        with_file(got, pool, bytes, text, ms)

def call(pool: Chan(File), op: U32, +xs: Row(), +text: String, ms: U32) -> IO(Reply()):
  +size = Nat.add(Nat.mul(4n, List.length(&2, U32, xs)), W.size(text, 0n))
  send(Nat.is_le(size, 67108864n), pool, put(op, put(U32.from_nat(size), pack(xs))), text, ms)

def ack(answer: Reply()) -> IO(Unit):
  match answer:
    case Done{Nil{}}:
      IO.pure(Unit, Unit{})
    case _:
      IO.die(Unit, 1, "bison: worker did not acknowledge command")

def tokenizer(path: String) -> IO(Chan(File)):
  do IO<Chan(File)>:
    +pool : Chan(File) <- Chan.new(File, 4)
    attach(pool, "/dev/fd/3")
    opened : Reply() <- call(pool, 1, Nil{}, path, 30000)
    ack(opened)
    attach(pool, "/dev/fd/4")
    attach(pool, "/dev/fd/5")
    attach(pool, "/dev/fd/6")
    return pool

def single(answer: Reply()) -> IO(U32):
  match answer:
    case Done{id <> Nil{}}:
      IO.pure(U32, id)
    case _:
      IO.die(U32, 1, "the tokenizer lacks a control token")

def control(pool: Chan(File), name: String) -> IO(U32):
  do IO<U32>:
    answer : Reply() <- call(pool, 2, Nil{}, name, 30000)
    single(answer)

def encode(pool: Chan(File), text: String) -> IO(Reply()):
  call(pool, 3, Nil{}, text, 30000)

def model(dir: String, slots: Row(), room: U32) -> IO(Chan(File)):
  do IO<Chan(File)>:
    +pool : Chan(File) <- Chan.new(File, 1)
    attach(pool, "/dev/fd/7")
    opened : Reply() <- call(pool, 1, room <> slots, dir, 120000)
    ack(opened)
    return pool

def forget(pool: Chan(File), key: U32) -> IO(Unit):
  do IO<Unit>:
    answer : Reply() <- call(pool, 3, [key], "", 30000)
    ack(answer)

def large(lo: U32, hi: U32) -> Nat:
  Nat.add(U32.to_nat(lo), Nat.mul(Nat.mul(U32.to_nat(hi), 65536n), 65536n))

def PassResult() -> Type:
  Result<&1, &1, U32 & String, Nat & (Nat & Row())>

def readings(ok: Bool, size: Nat, micros: Nat, logits: Row()) -> IO(PassResult()):
  match ok:
    case True{}:
      IO.pure(PassResult(), Done{(size, (micros, logits))})
    case False{}:
      IO.die(PassResult(), 1, "bison: wrong number of logits")

def measured(reply: Reply(), expected: Nat) -> IO(PassResult()):
  match reply:
    case Done{a <> b <> c <> d <> +logits}:
      readings(Nat.is_eq(List.length(&2, U32, logits), expected), large(a, b), large(c, d), logits)
    case Fail{why}:
      IO.pure(PassResult(), Fail{why})
    case _:
      IO.die(PassResult(), 1, "bison: malformed model reply")

def prepare(pool: Chan(File), offset: Nat, data: String) -> IO(Reply()):
  call(pool, 4, [U32.from_nat(offset)], data, 120000)

def run(pool: Chan(File), op: U32, +ids: Row(), score: Row(), key: U32, known: U32, expected: Nat) -> IO(PassResult()):
  +n = U32.from_nat(List.length(&2, U32, ids))
  do IO<PassResult()>:
    reply : Reply() <- call(pool, op, key <> known <> n <> List.append(&2, U32, ids, score), "", 300000)
    measured(reply, expected)

# The launcher's pipe has no other writer. Its EOF also covers SIGKILL.
def watch() -> IO(Unit):
  do IO<Unit>:
    file : File <- IO.try(File, File.open("/dev/fd/0", "r"))
    File & Result<&1, &1, U32 & String, Row()> <- File.read_bytes(file, 1)
    IO.exit(1)
