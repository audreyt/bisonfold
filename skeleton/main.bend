import Base
import ./backend.bend as B
import ./images.bend as I
import ./json.bend as J
import ./kernel.bend as K
import ./prompt.bend as P
import ./protocol.bend as Q
import ./session.bend as S
import ./softmax.bend as X
import ./wire.bend as W

# The server: it owns the loop. Each connection is a computation of its own. All
# requests meet in one queue, where one computation decides with the kernel,
# has the model run, and keeps the remembered states. Whatever can be decided
# without the machine is in the other modules, which have laws.

# ---------------------------------------------------------------------------
# The queue
# ---------------------------------------------------------------------------
type Outcome is Data:
  Ran{logits: List<&2, U32>, known: Bool, micros: Nat, extra: Nat}
  BadImage{}
  NoVision{}
  Refused{why: K.Reason}
  Broke{message: String}

type Task is Data:
  Task_{images: I.Input, head: List<&2, U32>, state: List<&2, U32>, questions: List<&2, List<&2, U32>>, wide: Nat, reply: Chan(Outcome)}

# What the queue knows of the model: its layers as beats, and how it may be used.
type Plan is Data:
  Plans{body: K.Body, beats: List<&2, Nat>, budget: Nat}

def tell(reply: Chan(Outcome), outcome: Outcome) -> IO(Unit):
  do IO<Unit>:
    sent : Result<&1, &1, Outcome, Unit> <- Chan.send(Outcome, reply, outcome)
    IO.pure(Unit, Unit{})

def forget_all(+engine: Chan(File), keys: List<&2, Nat>) -> IO(Unit):
  match keys:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case key <> rest:
      do IO<Unit>:
        B.forget(engine, U32.from_nat(key))
        forget_all(engine, rest)

def after_run(engine: Chan(File), result: B.PassResult(), +key: Nat, +known: Bool, +rooms: List<&2, K.Room>, +states: List<&2, S.State>, +next: Nat, +tokens: List<&2, U32>, +budget: Nat, reply: Chan(Outcome), extra: Nat) -> IO(S.Memory):
  match result:
    case Fail{(_, message)}:
      do IO<S.Memory>:
        tell(reply, Broke{message})
        return S.Holds{rooms, states, next}
    case Done{(+size, (micros, logits))}:
      do IO<S.Memory>:
        tell(reply, Ran{logits, known, micros, extra})
        forget_all(engine, S.dismiss(known, key, size, tokens, rooms, states, budget))
        return S.admit(known, key, size, tokens, rooms, states, next, budget)

def flag(known: Bool) -> U32:
  Bool.pick(U32, known, 1, 0)

def carry_out(+engine: Chan(File), +id: U32, +extra: Nat, verdict: K.Verdict, +key: Nat, +known: Bool, +rooms: List<&2, K.Room>, +states: List<&2, S.State>, +next: Nat, +tokens: List<&2, U32>, +questions: List<&2, List<&2, U32>>, +wide: Nat, beats: List<&2, Nat>, budget: Nat, +reply: Chan(Outcome)) -> IO(S.Memory):
  match verdict:
    case K.Refuse{why}:
      do IO<S.Memory>:
        tell(reply, Refused{why})
        return S.Holds{rooms, states, next}
    case K.Run{pass}:
      do IO<S.Memory>:
        result : B.PassResult() <- B.run(engine, I.operation(id), S.rows_of(known, tokens, questions), S.words(S.score(pass, beats, wide)),
          U32.from_nat(key), flag(known), Nat.mul(wide, List.length(&2, List<&2, U32>, questions)))
        after_run(engine, result, key, known, rooms, states, next, I.signature(id, tokens), budget, reply, extra)

def decided(engine: Chan(File), +id: U32, extra: Nat, +tokens: List<&2, U32>, +questions: List<&2, List<&2, U32>>, wide: Nat, reply: Chan(Outcome), memory: S.Memory, plan: Plan) -> IO(S.Memory):
  match memory plan:
    case S.Holds{+rooms, +states, +next} Plans{body, beats, budget}:
      +key = Maybe.default(&2, Nat, S.find(states, I.signature(id, tokens)), next)
      +known = K.recalls(key, rooms)
      carry_out(engine, id, extra, K.decide(body, known, List.length(&2, U32, tokens), S.lengths(questions)), key, known, rooms, states, next,
        tokens, questions, wide, beats, budget, reply)

def failed_image(why: Outcome, reply: Chan(Outcome), memory: S.Memory) -> IO(S.Memory):
  do IO<S.Memory>:
    tell(reply, why)
    return memory

def ready_image(ok: Bool, engine: Chan(File), id: U32, counts: B.Row(), head: B.Row(), tokens: B.Row(),
  questions: List<&2, List<&2, U32>>, wide: Nat, reply: Chan(Outcome), memory: S.Memory, plan: Plan) -> IO(S.Memory):
  match ok:
    case False{}:
      failed_image(BadImage{}, reply, memory)
    case True{}:
      +markers = I.insert(counts, Nil{})
      decided(engine, id, List.length(&2, U32, markers),
        List.append(&2, U32, head, List.append(&2, U32, markers, tokens)), questions, wide, reply, memory, plan)

def prepared(result: B.Reply(), n: Nat, engine: Chan(File), head: B.Row(), tokens: B.Row(),
  questions: List<&2, List<&2, U32>>, wide: Nat, reply: Chan(Outcome), memory: S.Memory, plan: Plan) -> IO(S.Memory):
  match result:
    case Done{_ <> Nil{}}:
      failed_image(NoVision{}, reply, memory)
    case Done{+id <> +counts}:
      ready_image(Bool.and(U32.is_gt(id, 0), I.valid(counts, n)), engine, id, counts, head, tokens, questions, wide, reply, memory, plan)
    case _:
      failed_image(BadImage{}, reply, memory)

# Only the queue owns the engine. No other request can replace a prepared
# image between the visual prefill and its text pass.
def perform(+engine: Chan(File), got: Maybe<&1, Task>, memory: S.Memory, plan: Plan) -> IO(S.Memory):
  match got:
    case None{}:
      IO.pure(S.Memory, memory)
    case Some{Task_{I.Invalid{}, _, _, _, _, reply}}:
      failed_image(BadImage{}, reply, memory)
    case Some{Task_{I.TextOnly{}, head, tokens, questions, wide, reply}}:
      decided(engine, 0, 0n, List.append(&2, U32, head, tokens), questions, wide, reply, memory, plan)
    case Some{Task_{I.Pictures{n, data}, +head, tokens, questions, wide, reply}}:
      do IO<S.Memory>:
        result : B.Reply() <- B.prepare(engine, List.length(&2, U32, head), data)
        prepared(result, n, engine, head, tokens, questions, wide, reply, memory, plan)

def queue(fuel: Nat, +engine: Chan(File), +tasks: Chan(Task), memory: S.Memory, +plan: Plan) -> IO(Unit):
  match fuel:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+more:
      do IO<Unit>:
        got : Maybe<&1, Task> <- Chan.recv(Task, tasks)
        after : S.Memory <- perform(engine, got, memory, plan)
        queue(more, engine, tasks, after, plan)

# ---------------------------------------------------------------------------
# One request for the model
# ---------------------------------------------------------------------------
type Desk is Data:
  Desks{labels: List<&2, String>, head: List<&2, U32>, tail: List<&2, U32>, most: Nat, tasks: Chan(Task), tokenizer: Chan(File)}

type Coded is Data:
  Ids{ids: List<&2, U32>}
  NoIds{}

def coded(result: Result<&1, &1, U32 & String, List<&2, U32>>) -> Coded:
  match result:
    case Done{ids}:
      Ids{ids}
    case Fail{_}:
      NoIds{}

def encode(tokenizer: Chan(File), text: String) -> IO(Coded):
  do IO<Coded>:
    result : B.Reply() <- B.encode(tokenizer, text)
    return coded(result)

def text_of(ask: P.Ask) -> String:
  match ask:
    case P.Asked{_, _, _, _, text}:
      text

# Start on all questions, then wait for each.
def encode_all(+tokenizer: Chan(File), asks: List<&2, P.Ask>, +before: String) -> IO(List<&2, Chan(Coded)>):
  match asks:
    case Nil{}:
      IO.pure(List<&2, Chan(Coded)>, Nil{})
    case ask <> rest:
      do IO<List<&2, Chan(Coded)>>:
        one : Chan(Coded) <- IO.fork(Coded, encode(tokenizer, before ++ text_of(ask)))
        others : List<&2, Chan(Coded)> <- encode_all(tokenizer, rest, before)
        return one <> others

def add_ids(one: Coded, others: Maybe<&2, List<&2, List<&2, U32>>>) -> Maybe<&2, List<&2, List<&2, U32>>>:
  match one others:
    case Ids{ids} Some{rest}:
      Some{ids <> rest}
    case _ _:
      None{}

def wait_all(chans: List<&2, Chan(Coded)>) -> IO(Maybe<&2, List<&2, List<&2, U32>>>):
  match chans:
    case Nil{}:
      IO.pure(Maybe<&2, List<&2, List<&2, U32>>>, Some{Nil{}})
    case +chan <> rest:
      do IO<Maybe<&2, List<&2, List<&2, U32>>>>:
        one : Coded <- IO.join(Coded, chan)
        others : Maybe<&2, List<&2, List<&2, U32>>> <- wait_all(rest)
        return add_ids(one, others)

def counts(asks: List<&2, P.Ask>) -> List<&2, Nat>:
  match asks:
    case Nil{}:
      Nil{}
    case P.Asked{_, _, _, count, _} <> rest:
      count <> counts(rest)

def reply_to(outcome: Outcome, +asks: List<&2, P.Ask>, wide: Nat, tokens: Nat, render: Nat, images: Nat) -> Q.Reply:
  match outcome:
    case Ran{logits, known, micros, extra}:
      Q.report(asks, X.shares(S.logit_rows(counts(asks), logits, wide)), 6n, Nat.add(extra, tokens), render, micros, known, images)
    case BadImage{}:
      Q.failure(422, "invalid image: use up to four PNG, JPEG or WebP images, 4 MiB each, 8 MiB total")
    case NoVision{}:
      Q.failure(503, "vision weights unavailable")
    case Refused{why}:
      Q.failure(400, Q.refusal(why))
    case Broke{message}:
      Q.failure(500, message)

def heard(got: Poll<&1, &1, Maybe<&1, Outcome>, Unit>) -> Outcome:
  match got:
    case Ready{Some{outcome}}:
      outcome
    case Ready{None{}}:
      Broke{"the model has stopped"}
    case Wait{_}:
      Broke{"the model timed out"}

def queued(sent: Poll<&1, &1, Result<&1, &1, Task, Unit>, Task>, reply: Chan(Outcome)) -> IO(Outcome):
  match sent:
    case Ready{Done{_}}:
      do IO<Outcome>:
        got : Poll<&1, &1, Maybe<&1, Outcome>, Unit> <- Chan.try_recv(Outcome, reply, 300000)
        return heard(got)
    case _:
      IO.pure(Outcome, Broke{"the model queue is unavailable"})

def run_tokens(+images: I.Input, +head: B.Row(), +state: List<&2, U32>, +questions: List<&2, List<&2, U32>>, +asks: List<&2, P.Ask>, +tasks: Chan(Task), +from: Nat) -> IO(Q.Reply):
  +wide = S.widest(counts(asks))
  image_count = I.count(images)
  do IO<Q.Reply>:
    +reply : Chan(Outcome) <- Chan.new(Outcome, 1)
    +now : Nat <- IO.now()
    sent : Poll<&1, &1, Result<&1, &1, Task, Unit>, Task> <- Chan.try_send(Task, tasks, Task_{images, head, state, questions, wide, reply}, 60000)
    outcome : Outcome <- queued(sent, reply)
    return reply_to(outcome, asks, wide, Nat.add(List.length(&2, U32, head), Nat.add(List.length(&2, U32, state), K.total(S.lengths(questions)))), Nat.mul(1000n, Nat.sub(now, from)), image_count)

def with_tokens(first: Coded, others: Maybe<&2, List<&2, List<&2, U32>>>, asks: List<&2, P.Ask>, desk: Desk, from: Nat, images: I.Input, user: B.Row()) -> IO(Q.Reply):
  match first others desk:
    case Ids{+ids} Some{+all} Desks{_, head, tail, _, tasks, _}:
      +n = S.shared(all, ids)
      run_tokens(images, List.append(&2, U32, head, user), List.take(&2, U32, ids, n), S.after_shared(all, n, tail), asks, tasks, from)
    case _ _ _:
      IO.pure(Q.Reply, Q.failure(500, "the text cannot be tokenized"))

def labels_of(desk: Desk) -> List<&2, String>:
  match desk:
    case Desks{labels, _, _, _, _, _}:
      labels

def tokenizer_of(desk: Desk) -> Chan(File):
  match desk:
    case Desks{_, _, _, _, _, tokenizer}:
      tokenizer

def user_turn(images: I.Input, tokenizer: Chan(File)) -> IO(B.Row()):
  match images:
    case I.Pictures{_, _}:
      IO.try(B.Row(), B.encode(tokenizer, "user\n"))
    case _:
      IO.pure(B.Row(), Nil{})

def ask(+body: J.Json, +desk: Desk, +images: I.Input) -> IO(Q.Reply):
  +asks = P.asks(P.inside(P.get(body, "questions")), labels_of(desk))
  +before = I.before(images, P.get(body, "state"))
  +tokenizer = tokenizer_of(desk)
  do IO<Q.Reply>:
    +from : Nat <- IO.now()
    first : Chan(Coded) <- IO.fork(Coded, encode(tokenizer, before))
    chans : List<&2, Chan(Coded)> <- encode_all(tokenizer, asks, before)
    one : Coded <- IO.join(Coded, first)
    others : Maybe<&2, List<&2, List<&2, U32>>> <- wait_all(chans)
    user : B.Row() <- user_turn(images, tokenizer)
    with_tokens(one, others, asks, desk, from, images, user)

def ask_if(problems: List<&2, J.Json>, body: J.Json, desk: Desk, images: I.Input) -> IO(Q.Reply):
  match problems images:
    case Nil{} I.Invalid{}:
      IO.pure(Q.Reply, Q.failure(422, "invalid images"))
    case Nil{} pics:
      ask(body, desk, pics)
    case some _:
      IO.pure(Q.Reply, Q.Says{422, J.JObject{Q.field("detail", J.JList{Q.list(some)}, J.JEnd{})}})

def ask_json(body: Maybe<&2, J.Json>, desk: Desk) -> IO(Q.Reply):
  match body:
    case None{}:
      IO.pure(Q.Reply, Q.failure(400, "the body is not JSON"))
    case Some{+x}:
      ask_if(Q.problems(x), x, desk, I.parse(P.get(x, "images")))

def ask_text(text: Maybe<&2, String>, desk: Desk) -> IO(Q.Reply):
  match text:
    case None{}:
      IO.pure(Q.Reply, Q.failure(400, "the body is not UTF-8"))
    case Some{t}:
      ask_json(J.parse(t), desk)

# ---------------------------------------------------------------------------
# Connections
# ---------------------------------------------------------------------------
type Line is Type:
  Open{socket: Socket, rest: List<&2, U32>}
  Shut{}

def take_in(got: Socket & Poll<&1, &1, Result<&1, &1, U32 & String, Maybe<&1, List<&2, U32>>>, Unit>, flow: W.Flow) -> Socket & W.Flow:
  match got:
    case (socket, Ready{Done{Some{bytes}}}):
      (socket, W.flow_on(flow, bytes))
    case (socket, _):
      (socket, W.Cut{})

# Read until the part is whole. A head has at most 256 pieces, and nobody may be silent for 5 minutes.
def pull(fuel: Nat, at: Socket & W.Flow) -> IO(Socket & W.Flow):
  match fuel at:
    case 0n Tuple{socket, _}:
      IO.pure(Socket & W.Flow, (socket, W.Cut{}))
    case 1n+more Tuple{socket, W.Whole{read, rest}}:
      IO.pure(Socket & W.Flow, (socket, W.Whole{read, rest}))
    case 1n+more Tuple{socket, W.Cut{}}:
      IO.pure(Socket & W.Flow, (socket, W.Cut{}))
    case 1n+more Tuple{socket, flow}:
      do IO<Socket & W.Flow>:
        got : Socket & Poll<&1, &1, Result<&1, &1, U32 & String, Maybe<&1, List<&2, U32>>>, Unit> <- TCP.try_recv_bytes(socket, 65536, 300000)
        pull(more, take_in(got, flow))

def hang_up(socket: Socket) -> IO(Line):
  do IO<Line>:
    Socket.close(socket)
    return Shut{}

def Sent() -> Type:
  Socket & Poll<&1, &1, Result<&1, &1, (U32 & String) & List<&2, U32>, Unit>, List<&2, U32>>

def sent_on(sent: Sent(), close: Bool, rest: List<&2, U32>) -> IO(Line):
  match sent close:
    case (socket, Ready{Done{_}}) False{}:
      IO.pure(Line, Open{socket, rest})
    case (socket, _) _:
      hang_up(socket)

def respond(socket: Socket, reply: Q.Reply, +close: Bool, rest: List<&2, U32>) -> IO(Line):
  do IO<Line>:
    sent : Sent() <- TCP.try_send(socket, Q.response(reply, close), 300000)
    sent_on(sent, close, rest)

def with_body(at: Socket & W.Flow, close: Bool, desk: Desk) -> IO(Line):
  match at:
    case (socket, W.Whole{read, rest}):
      do IO<Line>:
        reply : Q.Reply <- ask_text(W.text_of(List.reverse(&2, U32, read)), desk)
        respond(socket, reply, close, rest)
    case (socket, _):
      hang_up(socket)

def socket_of(sent: Sent()) -> Socket:
  match sent:
    case (socket, _):
      socket

def go_ahead(expects: Bool, socket: Socket) -> IO(Socket):
  match expects:
    case False{}:
      IO.pure(Socket, socket)
    case True{}:
      do IO<Socket>:
        sent : Sent() <- TCP.try_send(socket, "HTTP/1.1 100 Continue\r\n\r\n", 300000)
        return socket_of(sent)

def read_body(socket: Socket, rest: List<&2, U32>, length: Nat, close: Bool, expects: Bool, desk: Desk) -> IO(Line):
  do IO<Line>:
    ready : Socket <- go_ahead(expects, socket)
    at : Socket & W.Flow <- pull(16777218n, (ready, W.in_body(rest, length, Nil{})))
    with_body(at, close, desk)

def most_of(desk: Desk) -> Nat:
  match desk:
    case Desks{_, _, _, most, _, _}:
      most

def obey(order: W.Order, close: Bool, expects: Bool, socket: Socket, rest: List<&2, U32>, +desk: Desk) -> IO(Line):
  match order:
    case W.TellHealth{}:
      respond(socket, Q.health(), close, rest)
    case W.TellModels{}:
      respond(socket, Q.models(most_of(desk)), close, rest)
    case W.Read{length}:
      read_body(socket, rest, length, close, expects, desk)
    case W.NoLength{}:
      respond(socket, Q.failure(411, "Content-Length required"), True{}, Nil{})
    case W.TooLarge{}:
      respond(socket, Q.failure(413, "the body exceeds the request limit"), True{}, Nil{})
    case W.NotHere{}:
      respond(socket, Q.failure(404, "not found"), True{}, Nil{})
    case W.NotHttp{}:
      respond(socket, Q.failure(400, "this is not an HTTP request"), True{}, Nil{})

def with_head(+head: W.Head, limit: Nat, socket: Socket, rest: List<&2, U32>, desk: Desk) -> IO(Line):
  obey(W.order(head, limit), W.closes(head), W.expects(head), socket, rest, desk)

# A declared JSON body has room for the base64 expansion of 8 MiB of
# compressed images. Preserve the old bound for untyped requests.
def request_head(raw: Maybe<&2, String>, socket: Socket, rest: B.Row(), desk: Desk) -> IO(Line):
  match raw:
    case None{}:
      with_head(W.NoHead{}, 8388608n, socket, rest, desk)
    case Some{t}:
      +lines = String.split(W.no_returns(t), '\n')
      json = W.says(W.header(List.tail(&2, String, lines), "content-type:"), "application/json")
      with_head(W.head_lines(lines), Bool.pick(Nat, json, 16777216n, 8388608n), socket, rest, desk)

def one_request(at: Socket & W.Flow, desk: Desk) -> IO(Line):
  match at:
    case (socket, W.Whole{read, rest}):
      request_head(W.text_of(List.reverse(&2, U32, read)), socket, rest, desk)
    case (socket, _):
      hang_up(socket)

def connection(fuel: Nat, line: Line, +desk: Desk) -> IO(Unit):
  match fuel line:
    case _ Shut{}:
      IO.pure(Unit, Unit{})
    case 0n Open{socket, _}:
      Socket.close(socket)
    case 1n+more Open{socket, rest}:
      do IO<Unit>:
        at : Socket & W.Flow <- pull(256n, (socket, W.in_head(rest, 4n, Nil{})))
        next : Line <- one_request(at, desk)
        connection(more, next, desk)

# As good as endless: a request each millisecond would take 49 days.
def endless() -> Nat:
  4294967295n

def welcome(got: Listener & Result<&1, &1, U32 & String, Socket>, desk: Desk) -> IO(Listener):
  match got:
    case (listener, Done{socket}):
      do IO<Listener>:
        IO.spawn(Unit, connection(endless(), Open{socket, Nil{}}, desk))
        return listener
    case (listener, Fail{_}):
      do IO<Listener>:
        IO.sleep(100)
        return listener

def listen(fuel: Nat, listener: Listener, +desk: Desk) -> IO(Unit):
  match fuel:
    case 0n:
      Listener.close(listener)
    case 1n+more:
      do IO<Unit>:
        got : Listener & Result<&1, &1, U32 & String, Socket> <- TCP.accept(listener)
        next : Listener <- welcome(got, desk)
        listen(more, next, desk)

# ---------------------------------------------------------------------------
# The start
# ---------------------------------------------------------------------------
type Options is Data:
  Opts{dir: String, port: U32, room: U32, most: Nat}
  BadOption{name: String}

def set_number(+name: String, value: Maybe<&2, U32>, +dir: String, +port: U32, +room: U32, +most: Nat) -> Options:
  match value:
    case None{}:
      BadOption{name}
    case Some{+n}:
      Bool.pick(Options, String.eq(name, "--port"), Opts{dir, n, room, most},
        Bool.pick(Options, String.eq(name, "--state-memory-gb"), Opts{dir, port, n, most},
          Bool.pick(Options, String.eq(name, "--max-tokens"), Opts{dir, port, room, U32.to_nat(n)}, BadOption{name})))

def set_option(is_dir: Bool, name: String, +value: String, o: Options) -> Options:
  match is_dir o:
    case _ BadOption{bad}:
      BadOption{bad}
    case True{} Opts{_, port, room, most}:
      Opts{value, port, room, most}
    case False{} Opts{dir, port, room, most}:
      set_number(name, U32.read(value), dir, port, room, most)

def options(args: List<String>, o: Options) -> Options:
  match args:
    case Nil{}:
      o
    case Con{name, Nil{}}:
      BadOption{name}
    case Con{+name, Con{value, rest}}:
      options(rest, set_option(String.eq(name, "--model"), name, value, o))

def close_with(got: File & Result<&1, &1, U32 & String, String>) -> IO(String):
  match got:
    case (file, text):
      do IO<String>:
        File.close(file)
        IO.pass(String, text)

def read_whole(+path: String) -> IO(String):
  do IO<String>:
    file : File <- IO.try(File, File.open(path, "r"))
    got : File & Result<&1, &1, U32 & String, String> <- File.read(file, 16777216)
    close_with(got)

def must(-A: Data, x: Maybe<&2, A>, message: String) -> IO(A):
  match x:
    case Some{value}:
      IO.pure(A, value)
    case None{}:
      IO.die(A, 1, message)

def layers(kinds: J.Json) -> List<&2, K.Layer>:
  match kinds:
    case J.JItem{kind, rest}:
      Bool.pick(K.Layer, P.is_type(kind, "full_attention"), K.Full{}, K.Sliding{}) <> layers(rest)
    case _:
      Nil{}

def whole_number(x: J.Json) -> Maybe<&2, Nat>:
  match x:
    case J.JNumber{text}:
      Nat.read(text)
    case _:
      None{}

def window_of(+text: J.Json, +attention: J.Json) -> Maybe<&2, Nat>:
  Bool.pick(Maybe<&2, Nat>, Bool.and(P.is_type(P.get(attention, "full_attention"), "block_bidirectional"),
    P.is_type(P.get(attention, "sliding_attention"), "causal")), whole_number(P.get(text, "sliding_window")), None{})

# Pieces of the state are as long as the window.
def plan_for(+config: J.Json, room: U32, most: Nat) -> IO(Plan):
  +text = P.get(config, "text_config")
  do IO<Plan>:
    +window : Nat <- must(Nat, window_of(text, P.get(P.get(config, "baseten_modeling_overrides"), "attention")), "config.json has another kind of attention")
    return Plans{K.Can{Nat.sub(window, 1n), Nat.sub(window, 1n), most}, S.beat_codes(K.walk(layers(P.inside(P.get(text, "layer_types"))))),
      Nat.mul(U32.to_nat(room), 1073741824n)}

def words(tokenizer: Chan(File), text: String) -> IO(List<&2, U32>):
  IO.try(List<&2, U32>, B.encode(tokenizer, text))

def one_token(ids: List<&2, U32>) -> Maybe<&2, U32>:
  match ids:
    case Con{id, Nil{}}:
      Some{id}
    case _:
      None{}

def slots(+tokenizer: Chan(File), labels: List<&2, String>) -> IO(List<&2, U32>):
  match labels:
    case Nil{}:
      IO.pure(List<&2, U32>, Nil{})
    case label <> rest:
      do IO<List<&2, U32>>:
        ids : List<&2, U32> <- words(tokenizer, label)
        id : U32 <- must(U32, one_token(ids), "a label is not one token")
        others : List<&2, U32> <- slots(tokenizer, rest)
        return id <> others

# The control tokens enter here, by number, around the text of each request.
def desk_for(+tokenizer: Chan(File), +labels: List<&2, String>, most: Nat, tasks: Chan(Task)) -> IO(Desk):
  do IO<Desk>:
    bos : U32 <- B.control(tokenizer, "<bos>")
    +open : U32 <- B.control(tokenizer, "<|turn>")
    +close : U32 <- B.control(tokenizer, "<turn|>")
    think : U32 <- B.control(tokenizer, "<|channel>")
    thought : U32 <- B.control(tokenizer, "<channel|>")
    system : List<&2, U32> <- words(tokenizer, "system\n" ++ P.system())
    +line : List<&2, U32> <- words(tokenizer, "\n")
    model : List<&2, U32> <- words(tokenizer, "model\n")
    thinking : List<&2, U32> <- words(tokenizer, "thought\n")
    return Desks{labels,
      bos <> open <> List.append(&2, U32, system, close <> List.append(&2, U32, line, open <> Nil{})),
      close <> List.append(&2, U32, line, open <> List.append(&2, U32, model, think <> List.append(&2, U32, thinking, thought <> Nil{}))),
      most, tasks, tokenizer}

def start(o: Options) -> IO(Unit):
  match o:
    case BadOption{name}:
      IO.die(Unit, 2, "bison: wrong option " ++ name ++ "\nusage: bison --model DIR [--port N] [--state-memory-gb N] [--max-tokens N]")
    case Opts{+dir, +port, +room, +most}:
      +labels = P.labels()
      do IO<Unit>:
        text : String <- read_whole(dir ++ "/config.json")
        config : J.Json <- must(J.Json, J.parse(text), "config.json is not JSON")
        plan : Plan <- plan_for(config, room, most)
        +tokenizer : Chan(File) <- B.tokenizer(dir ++ "/tokenizer.json")
        ids : List<&2, U32> <- slots(tokenizer, labels)
        engine : Chan(File) <- B.model(dir, ids, room)
        +tasks : Chan(Task) <- Chan.new(Task, 64)
        desk : Desk <- desk_for(tokenizer, labels, most, tasks)
        IO.spawn(Unit, queue(endless(), engine, tasks, S.Holds{Nil{}, Nil{}, 0n}, plan))
        listener : Listener <- IO.try(Listener, TCP.listen("127.0.0.1", port))
        IO.print_err("bison-1 ready on http://127.0.0.1:" ++ U32.show(port))
        listen(endless(), listener, desk)

def main() -> IO(Unit):
  do IO<Unit>:
    IO.spawn(Unit, B.watch())
    args : List<String> <- IO.args()
    start(options(List.tail(&1, String, args), Opts{"", 11538, 8, 131072n}))
