
"""Hard cases for the server's own HTTP: split and joined requests, wrong ones, clients that leave, many states."""
import sys, json, socket, time, http.client, subprocess
port=int(sys.argv[1]) if len(sys.argv)>1 else 11538
noul={"type":"noul","instructions":"Is this about money?"}
def req(state,close=False,extra=b"",path=b"/v1/systemone"):
    b=json.dumps({"state":state,"questions":{"a":noul}},ensure_ascii=False).encode()
    return b"POST "+path+b" HTTP/1.1\r\nHost: x\r\nCONTENT-length: "+str(len(b)).encode()+b"\r\n"+(b"Connection: close\r\n" if close else b"")+extra+b"\r\n"+b
def conn(): s=socket.create_connection(("127.0.0.1",port),timeout=60); return s,s.makefile("rb")
def answer(f):
    line=f.readline().decode(); h={}
    while (l:=f.readline().strip()): k,v=l.decode().split(":",1); h[k.lower()]=v.strip()
    return (int(line.split()[1]) if line else 0),json.loads(f.read(int(h["content-length"]))) if "content-length" in h else None
bad=0
def say(ok,what,more=""):
    global bad; bad+=not ok; print("ok  " if ok else "FAIL",what,more,flush=True)
s,f=conn()
for b in req("I paid 5 euros. \u4ed8\u6b3e \U0001f4b6"): s.sendall(bytes([b])) if True else None
r=answer(f); say(r[0]==200,"one byte at a time",str(r[1]["answers"]))
s.sendall(req("first")+req("second")+b"GET /health HTTP/1.1\r\n\r\n"); a=[answer(f) for _ in range(3)]; say([x[0] for x in a]==[200]*3 and a[2][1]=={"status":"ok"},"three requests in one packet, same connection")
s.sendall(req("last",close=True)); r=answer(f); say(r[0]==200 and f.read()==b"","connection closes when asked")
s,f=conn(); s.sendall(req("x"*300,extra=b"Expect: 100-continue\r\n")); l=f.readline(); f.readline(); say(l.startswith(b"HTTP/1.1 100") and answer(f)[0]==200,"100 Continue")
for name,raw,want in [("no length",b"POST /v1/systemone HTTP/1.1\r\n\r\n",411),("chunked",b"POST /v1/systemone HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n",411),("too large",b"POST /v1/systemone HTTP/1.1\r\nContent-Length: 8388609\r\n\r\n",413),("huge length",b"POST /v1/systemone HTTP/1.1\r\nContent-Length: 99999999999999999999999\r\n\r\n",None),("negative length",b"POST /v1/systemone HTTP/1.1\r\nContent-Length: -5\r\n\r\n",411),
    ("not HTTP",b"hello\r\n\r\n",400),("not UTF-8",b"POST /v1/systemone HTTP/1.1\r\nContent-Length: 2\r\n\r\n\xff\xfe",400),("deep nesting",(lambda b:b"POST /v1/systemone HTTP/1.1\r\nContent-Length: "+str(len(b)).encode()+b"\r\n\r\n"+b)(b"["*200000),400),
    ("repeated question",(lambda b:b"POST /v1/systemone HTTP/1.1\r\nContent-Length: "+str(len(b)).encode()+b"\r\n\r\n"+b)(b'{"state":"s","questions":{"a":{"type":"noul"},"a":{"type":"noul"}}}'),422)]:
    s,f=conn(); s.sendall(raw)
    try: r=answer(f)
    except Exception as e: r=(repr(e),None)
    say(r[0]==want or (want is None and r[0] in (411,413)),name,f"{r[0]} {json.dumps(r[1])[:110]}")
for _ in range(30): s,f=conn(); s.sendall(req("gone")[:60]); s.close()
for _ in range(10): s,f=conn(); s.sendall(req("gone after asking")); s.close()
idle=[conn() for _ in range(100)]
s,f=conn(); s.sendall(req("still here")); say(answer(f)[0]==200,"answers after 40 clients left and with 100 idle")
c=http.client.HTTPConnection("127.0.0.1",port,timeout=120)
def ask(state): c.request("POST","/v1/systemone",json.dumps({"state":state,"questions":{"a":noul}})); r=json.loads(c.getresponse().read()); return r["timing"]["state_cached"],r["answers"]["a"]["noul"]
one=ask("the first state"); two=ask("the first state"); say(two[0] and abs(one[1]-two[1])<.01,"a state is remembered",f"{one} {two}")
sys.exit(bool(bad))
