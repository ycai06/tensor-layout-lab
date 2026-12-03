"""Minimize full-CTA rendezvous for an ordered ring of asynchronous transpose tiles."""
from collections import deque
from dataclasses import dataclass
import z3


@dataclass(frozen=True,order=True)
class Phase:
    issued: int
    consumed: int
    published: int


START=Phase(0,0,0)


def validate(total,slots,lookahead):
    if any(type(v) is not int for v in (total,slots,lookahead)) or total<1 or not 1<=slots<=8 or lookahead<0:
        raise ValueError("Expected positive tile count, 1–8 stage slots, and nonnegative lookahead")


def next_phases(prev,total,slots,lookahead):
    # A read needs publication at the preceding barrier. A reused slot needs
    # consumption before this phase begins. Issuing may precede reading within
    # a phase, so every newly issued, unpublished group remains eligible then.
    for consumed in range(prev.published,prev.consumed-1,-1):
        for issued in range(min(total,prev.consumed+slots),prev.issued-1,-1):
            if consumed>prev.consumed and issued-prev.published<min(lookahead,total-consumed):
                continue
            for published in range(issued,prev.published-1,-1):
                p=Phase(issued,consumed,published)
                if p!=prev:
                    yield p


def optimal(total,slots,lookahead=0):
    validate(total,slots,lookahead)
    todo=deque([START])
    parent={START:None}
    while todo:
        prev=todo.popleft()
        for nxt in next_phases(prev,total,slots,lookahead):
            if nxt in parent: continue
            parent[nxt]=prev
            if nxt.consumed==total:
                phases=[]
                while nxt!=START:
                    phases.append(nxt)
                    nxt=parent[nxt]
                return list(reversed(phases))
            todo.append(nxt)
    return None


def check(total,slots,lookahead,phases):
    validate(total,slots,lookahead)
    prev=START
    for phase in phases:
        i,r,p=phase.issued,phase.consumed,phase.published
        if not (prev.issued<=i<=total and i<=prev.consumed+slots and
                prev.consumed<=r<=prev.published and prev.published<=p<=i and phase!=prev):
            return False
        if r>prev.consumed and i-prev.published<min(lookahead,total-r):
            return False
        prev=phase
    return prev==Phase(total,total,total)


def shorter_query(total,slots,lookahead,barriers):
    """A separate ordered-phase encoding. Empty phases allow padding a shorter schedule."""
    validate(total,slots,lookahead)
    solver=z3.Solver()
    if barriers<0:
        solver.add(z3.BoolVal(False))
        return solver
    i0=r0=p0=0
    for t in range(barriers+1):
        i,r,p=z3.Ints(f"issued{t} consumed{t} published{t}")
        solver.add(i>=i0,i<=total,i<=r0+slots,r>=r0,r<=p0,p>=p0,p<=i)
        solver.add(z3.Implies(r>r0,z3.Or(i-p0>=lookahead,i-p0>=total-r)))
        i0,r0,p0=i,r,p
    solver.add(r0==total)
    return solver


def expand(tile,total,slots,lookahead,phases,valid_words=None):
    if not check(total,slots,lookahead,phases):
        raise ValueError("Invalid phase schedule")
    if tile.xor_bits<0 or tile.width%(2**tile.xor_bits): raise ValueError("Invalid XOR field")
    n=tile.height*tile.width
    if valid_words is None: valid_words=total*n*tile.words
    if not 0<=valid_words<=total*n*tile.words: raise ValueError("Invalid logical size")
    bars={f"phase{i}":list(range(n)) for i in range(len(phases)-1)}
    threads=[]
    for t in range(n):
        prog=[]
        prev=START
        def emit(k,r,c,kind):
            start=(k*n+r*tile.width+c)*tile.words
            tagged=[x+1 if x<valid_words else 0 for x in range(start,start+tile.words)]
            idx=(k%slots)*tile.slots+tile.location(r,c)
            prog.append([kind,idx,tagged])
        for j,phase in enumerate(phases):
            for k in range(prev.issued,phase.issued):
                r,c=divmod(t,tile.width)
                emit(k,r,c,"async")
                prog.append(["commit"])
            for k in range(prev.consumed,phase.consumed):
                c,r=divmod(t,tile.height)
                emit(k,r,c,"read")
            if phase.published>prev.published:
                prog.append(["wait",phase.issued-phase.published])
            if j<len(phases)-1:
                prog.append(["barrier",f"phase{j}"])
            prev=phase
        threads.append(prog)
    return {"capacity_words":slots*tile.slots,"threads":threads,"barriers":bars}


def frontier(steps,slots,lookahead):
    stride=slots-lookahead
    return (steps//2)*min(2*stride,slots)+(steps%2)*stride


def minimum_barriers(total,slots,lookahead=0):
    """Exact for ordered tiles, FIFO groups, full-CTA publications, and fixed slot ownership."""
    validate(total,slots,lookahead)
    if total<=slots:
        return 1
    if lookahead>=slots:
        return None
    stride=slots-lookahead
    pair=min(2*stride,slots)
    pairs,residue=divmod(total-slots-1,pair)
    return 2*pairs+(1 if residue+1<=stride else 2)+2


def construct(total,slots,lookahead=0):
    count=minimum_barriers(total,slots,lookahead)
    if count is None: return None
    if count==1:
        return [Phase(total,0,total),Phase(total,total,total)]
    k=count-2
    phases=[]
    for j in range(k+1):
        read=frontier(j,slots,lookahead)
        issued=slots+(frontier(j-1,slots,lookahead) if j else 0)
        published=frontier(j+1,slots,lookahead) if j<k else read
        phases.append(Phase(issued,read,published))
    phases.extend([Phase(total,phases[-1].consumed,total),Phase(total,total,total)])
    return phases
