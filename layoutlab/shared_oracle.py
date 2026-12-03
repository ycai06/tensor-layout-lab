"""Independent exhaustive small-CTA oracle. Advance threads, copy engines or rendezvous."""
from collections import deque
from itertools import combinations


def enumerate_program(spec,limit=200000):
    programs=spec["threads"]
    n=len(programs)
    events={}
    waits={}
    for t,prog in enumerate(programs):
        pending=[]
        groups=[]
        for pc,ins in enumerate(prog):
            op=ins[0]
            if op in ("async","write","read"):
                events[t,pc]=(len(events),ins[1],ins[2],op)
            if op=="async":
                pending.append(events[t,pc][0])
            elif op=="commit":
                groups.append(tuple(pending))
                pending=[]
            elif op=="wait":
                tail=ins[1]
                waits[t,pc]=sum(1<<i for group in groups[:max(0,len(groups)-tail)] for i in group)
    pairs=set()
    for a,b in combinations(events.values(),2):
        i,off,ws,op=a
        j,pos,vs,kind=b
        if (op!="read" or kind!="read") and max(off,pos)<min(off+len(ws),pos+len(vs)):
            pairs.add((i,j))
    initial=tuple(spec.get("initial",{}).get(str(i)) for i in range(spec["capacity_words"]))
    start=((0,)*n,0,initial)
    seen={start}
    todo=deque([start])
    order=set()
    mismatch=False
    terminals=0
    while todo:
        pcs,finished,mem=todo.popleft()
        done=finished
        candidates=[]
        for (t,pc),(i,_,_,op) in events.items():
            if pc<pcs[t] and op!="async": done|=1<<i
        def advance(threads,event=None,async_done=None):
            nonlocal mismatch
            nxt=list(pcs)
            for t in threads: nxt[t]+=1
            contents=mem
            if event is not None:
                i,off,words,op=event
                for a,b in pairs:
                    if a==i and (done>>b)&1: order.add((b,a))
                    if b==i and (done>>a)&1: order.add((a,b))
                if op=="read":
                    mismatch |= tuple(words)!=mem[off:off+len(words)]
                else:
                    contents=mem[:off]+tuple(words)+mem[off+len(words):]
            candidates.append((tuple(nxt),finished if async_done is None else finished|(1<<async_done),contents))
        for (t,pc),event in events.items():
            i,_,_,op=event
            if op=="async" and pc<pcs[t] and not finished>>i&1:
                advance((),event,i)
        for t,pc in enumerate(pcs):
            if pc==len(programs[t]): continue
            ins=programs[t][pc]
            if ins[0]=="barrier":
                members=spec["barriers"][ins[1]]
                if t==min(members) and all(pcs[m]<len(programs[m]) and programs[m][pcs[m]]==ins for m in members):
                    advance(members)
            elif ins[0]=="wait":
                if waits[t,pc]&~finished==0: advance((t,))
            elif ins[0] in ("read","write"):
                advance((t,),events[t,pc])
            else:
                advance((t,))
        if all(pc==len(prog) for pc,prog in zip(pcs,programs,strict=True)) and not candidates:
            terminals+=1
        for candidate in candidates:
            if candidate not in seen:
                if len(seen)>=limit: raise ValueError("Exhaustive oracle state limit reached")
                seen.add(candidate)
                todo.append(candidate)
    race=any((b,a) in order for a,b in order)
    status="deadlock" if not terminals else ("race" if race else "wrong_value" if mismatch else "proved")
    return {"status":status,"reachable_states":len(seen),"terminal_states":terminals}


