"""Time of the running server by length of the request: a new state, then the same state again."""
import sys, json, http.client, itertools, time
port=int(sys.argv[1]) if len(sys.argv)>1 else 11538
c=http.client.HTTPConnection("127.0.0.1",port,timeout=300); serial=itertools.count(int(time.time()))
def ask(state,n):
    q={f"q{i}":{"type":"noul","instructions":f"Does the text say that order {i} was late?"} for i in range(n)}
    t=time.perf_counter(); c.request("POST","/v1/systemone",json.dumps({"state":state,"questions":q})); r=json.loads(c.getresponse().read())
    return (time.perf_counter()-t)*1e3,r["usage"]["input_tokens"],r["timing"]["state_cached"]
med=lambda v:sorted(v)[len(v)//2]
for n,sizes in ((1,(1,10,30,80,200,330)),(8,(10,80,200))):
    for words in sizes:
        new,again=[],[]
        for _ in range(7 if words<60 else 3):
            k=next(serial); s=" ".join(f"Order {k}-{i} was late." for i in range(words)); a,b=ask(s,n),ask(s,n); assert (a[2],b[2])==(False,True); new.append(a[0]); again.append(b[0])
        print(f"questions={n} tokens={a[1]:5d}  new state {med(new):7.1f} ms  same state again {med(again):6.1f} ms ({med(new)/med(again):.1f}x)",flush=True)
