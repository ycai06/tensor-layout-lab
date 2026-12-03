"""Check word ownership and provenance in finite CTA schedules with named rendezvous."""
from collections import defaultdict, deque
from dataclasses import dataclass

from .layout import fields


class ScheduleError(ValueError):
    pass


@dataclass(frozen=True)
class Node:
    kind: str
    thread: int
    pc: int
    address: int | None = None
    words: tuple = ()


class Graph:
    def __init__(self):
        self.nodes=[]
        self.pred=[]
        self.succ=[]
        self.cells=defaultdict(list)

    def node(self,kind,tid,pc,address=None,words=()):
        idx=len(self.nodes)
        self.nodes.append(Node(kind,tid,pc,address,tuple(words)))
        self.pred.append(set())
        self.succ.append(set())
        if address is not None:
            for a in range(address,address+len(words)):
                self.cells[a].append(idx)
        return idx

    def connect(self,before,after):
        if before is not None:
            self.pred[after].add(before)
            self.succ[before].add(after)

    def order(self,extra=None):
        remaining=[len(v) for v in self.pred]
        if extra: remaining[extra[1]]+=1
        ready=deque(i for i,k in enumerate(remaining) if k==0)
        order=[]
        while ready:
            node=ready.popleft()
            order.append(node)
            successors=sorted(self.succ[node])
            if extra and node==extra[0]: successors.append(extra[1])
            for v in successors:
                remaining[v]-=1
                if remaining[v]==0: ready.append(v)
        return order

    def cycle(self,order):
        pending=set(range(len(self.nodes)))-set(order)
        trail=[]
        seen={}
        v=min(pending)
        while v not in seen:
            seen[v]=len(trail)
            trail.append(v)
            v=min(self.pred[v]&pending)
        return [v,*reversed(trail[seen[v]+1:]),v]


def validate(spec):
    fields(spec,("capacity_words","threads","barriers"),("initial",))
    capacity=spec["capacity_words"]
    threads=spec["threads"]
    groups=spec["barriers"]
    if type(capacity) is not int or capacity<=0 or not isinstance(threads,list) or not 1<=len(threads)<=1024:
        raise ScheduleError("Expected a positive shared allocation and 1–1024 threads")
    if not isinstance(groups,dict):
        raise ScheduleError("Expected named barrier participant lists")
    for label,members in groups.items():
        if not isinstance(label,str) or not isinstance(members,list) or not members or any(
            type(t) is not int or not 0<=t<len(threads) for t in members) or len(set(members))!=len(members):
            raise ScheduleError("Invalid barrier participant list")
    initial=spec.get("initial",{})
    if not isinstance(initial,dict):
        raise ScheduleError("Expected initial word map")
    for a,v in initial.items():
        if not isinstance(a,str) or not a.isascii() or not a.isdigit() or str(int(a))!=a or int(a)>=capacity or type(v) is not int:
            raise ScheduleError("Invalid initialized word")
    return capacity,threads,groups


def build(spec):
    capacity,threads,groups=validate(spec)
    graph=Graph()
    barrier_nodes={key:graph.node("barrier",-1,i) for i,key in enumerate(groups)}
    participants={key:set() for key in groups}
    for tid,program in enumerate(threads):
        if not isinstance(program,list):
            raise ScheduleError("Expected a per-thread program")
        prev=None
        current=[]
        committed=deque()
        for pc,ins in enumerate(program):
            if not isinstance(ins,list) or not ins or not isinstance(ins[0],str):
                raise ScheduleError("Expected an instruction array")
            kind,*args=ins
            if kind in ("write","read","async"):
                if len(args)!=2 or type(args[0]) is not int or not isinstance(args[1],list):
                    raise ScheduleError("Expected address and word values")
                a,words=args
                if len(words) not in (1,2,4) or any(type(w) is not int for w in words):
                    raise ScheduleError("Expected one, two or four tagged words")
                if a<0 or a+len(words)>capacity or a%len(words):
                    raise ScheduleError(f"Out-of-bounds or misaligned access by thread {tid} at pc {pc}")
                if kind=="async":
                    node=graph.node("issue",tid,pc)
                    completion=graph.node("async_write",tid,pc,a,words)
                    graph.connect(node,completion)
                    current.append(completion)
                else:
                    node=graph.node(kind,tid,pc,a,words)
            elif kind=="commit" and not args:
                node=graph.node(kind,tid,pc)
                committed.append(current)
                current=[]
            elif kind=="wait" and len(args)==1 and type(args[0]) is int and 0<=args[0]<=7:
                node=graph.node(kind,tid,pc)
                while len(committed)>args[0]:
                    for completion in committed.popleft():
                        graph.connect(completion,node)
            elif kind=="barrier" and len(args)==1 and isinstance(args[0],str) and args[0] in groups:
                label=args[0]
                if tid not in groups[label] or tid in participants[label]:
                    raise ScheduleError(f"Unexpected or repeated arrival at {label}")
                participants[label].add(tid)
                node=barrier_nodes[label]
            else:
                raise ScheduleError(f"Unknown or malformed instruction {ins}")
            graph.connect(prev,node)
            prev=node
        if current or any(committed):
            raise ScheduleError(f"Thread {tid} has asynchronous copies without a guaranteed final wait")
    for label,members in groups.items():
        if participants[label]!=set(members):
            raise ScheduleError(f"Missing arrival at {label}")
    return graph


def simulate(graph,initial,order):
    if len(order)!=len(graph.nodes) or set(order)!=set(range(len(graph.nodes))):
        raise ScheduleError("Replay requires every node exactly once")
    done=set()
    values={int(a):(None,w) for a,w in initial.items()}
    first=None
    for idx in order:
        if not graph.pred[idx]<=done:
            raise ScheduleError("Replay violates program, barrier or wait order")
        done.add(idx)
        node=graph.nodes[idx]
        for offset,w in enumerate(node.words):
            address=node.address+offset
            if node.kind=="read":
                writer,actual=values.get(address,(None,None))
                if w!=actual and first is None:
                    first={"read":idx,"word":address,"expected":w,"actual":actual,"writer":writer}
            else:
                values[address]=(idx,w)
    return first


def verify_shared(spec):
    try:
        graph=build(spec)
    except ValueError as error:
        return {"status":"invalid","reason":str(error)}
    order=graph.order()
    if len(order)!=len(graph.nodes):
        return {"status":"deadlock","cycle":graph.cycle(order)}
    ancestors=[0]*len(order)
    for idx in order:
        mask=0
        for pred in graph.pred[idx]:
            mask |= ancestors[pred] | 1<<pred
        ancestors[idx]=mask
    examined=0
    for address,events in graph.cells.items():
        for j,a in enumerate(events):
            for b in events[:j]:
                if graph.nodes[a].kind==graph.nodes[b].kind=="read":
                    continue
                examined+=1
                if not (ancestors[a]>>b & 1 or ancestors[b]>>a & 1):
                    runs=[]
                    for pair in ((a,b),(b,a)):
                        seq=graph.order(pair)
                        mismatch=simulate(graph,spec.get("initial",{}),seq)
                        runs.append({"order":seq,"first_mismatch":mismatch})
                    return {"status":"race","word":address,"pair":[a,b],"schedules":runs}
    mismatch=simulate(graph,spec.get("initial",{}),order)
    if mismatch:
        return {"status":"wrong_value","witness":mismatch,"order":order}
    return {"status":"proved","nodes":len(order),"conflict_pairs_checked":examined,
            "read_words":sum(len(n.words) for n in graph.nodes if n.kind=="read"),
            "shared_words_touched":len(graph.cells)}


def replay(spec,result):
    status=result["status"]
    if status in ("invalid","proved"):
        return verify_shared(spec)==result
    graph=build(spec)
    if status=="deadlock":
        cycle=result["cycle"]
        return len(cycle)>=2 and cycle[0]==cycle[-1] and all(
            type(a) is int and 0<=a<len(graph.nodes) and b in graph.succ[a] for a,b in zip(cycle,cycle[1:]))
    if status=="wrong_value":
        return bool(result["witness"]) and simulate(graph,spec.get("initial",{}),result["order"])==result["witness"]
    if status!="race" or len(result["schedules"])!=2: return False
    a,b=result["pair"]
    if a==b or not all(0<=i<len(graph.nodes) for i in (a,b)): return False
    if graph.nodes[a].kind==graph.nodes[b].kind=="read": return False
    if not all(i in graph.cells[result["word"]] for i in (a,b)): return False
    for pair,w in zip(((a,b),(b,a)),result["schedules"],strict=True):
        seq=w["order"]
        if simulate(graph,spec.get("initial",{}),seq)!=w["first_mismatch"] or seq.index(pair[0])>=seq.index(pair[1]):
            return False
    return True


if __name__=="__main__":
    import argparse
    import json
    from pathlib import Path
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec",type=Path)
    p.add_argument("--output",type=Path)
    p.add_argument("--replay",type=Path)
    a=p.parse_args()
    spec=json.loads(a.spec.read_text())
    if a.replay:
        result=json.loads(a.replay.read_text())
        if not replay(spec,result) or verify_shared(spec)["status"]!=result["status"]:
            raise SystemExit("Witness does not replay")
        print("Replayed",result["status"])
    else:
        result=verify_shared(spec)
        text=json.dumps(result,indent=2)+"\n"
        if a.output: a.output.write_text(text)
        print(text,end="")
