"""Build explicit synchronous or cp.async ring-buffer schedules for shared transposition."""
from dataclasses import dataclass


@dataclass(frozen=True)
class Tile:
    height: int
    width: int
    words: int = 1
    padding: int = 0
    xor_bits: int = 0

    def location(self,row,col):
        return (row*(self.width+self.padding)+(col^(row%2**self.xor_bits)))*self.words

    @property
    def slots(self):
        return self.height*(self.width+self.padding)*self.words


def pipeline(tile,count,stages=2,mode="split",scope="cta",keep=None,release=True,valid_words=None,
             stale_slot=False,ready=True):
    if min(tile.height,tile.width,count,stages)<=0 or stages>8 or tile.words not in (1,2,4) or tile.padding<0:
        raise ValueError("Invalid tile or ring configuration")
    if tile.xor_bits<0 or tile.width%(2**tile.xor_bits):
        raise ValueError("XOR field must fit rows")
    if mode not in ("split","deferred","synchronous") or scope not in ("cta","warp"):
        raise ValueError("Unknown pipeline schedule")
    if mode=="deferred" and stages<2: raise ValueError("Deferred refill needs at least two slots")
    n=tile.height*tile.width
    total=count*n*tile.words
    if valid_words is None: valid_words=total
    if not 0<=valid_words<=total: raise ValueError("Invalid logical length")
    groups={}
    threads=[]
    for t in range(n):
        ops=[]
        def barrier(label):
            start=0 if scope=="cta" else 32*(t//32)
            members=list(range(start,n if scope=="cta" else min(n,start+32)))
            key=f"{label}.{start}"
            groups[key]=members
            ops.append(["barrier",key])
        def access(k,read):
            if read:
                c,r=divmod(t,tile.height)
            else:
                r,c=divmod(t,tile.width)
            slot=(k+int(stale_slot and read))%stages
            address=slot*tile.slots+tile.location(r,c)
            elem=(k*n+r*tile.width+c)*tile.words
            words=[p+1 if p<valid_words else 0 for p in range(elem,elem+tile.words)]
            op="read" if read else ("write" if mode=="synchronous" else "async")
            ops.append([op,address,words])
            if op=="async": ops.append(["commit"])
        for k in range(min(stages,count)): access(k,False)
        for k in range(count):
            if mode!="synchronous":
                # For deferred refill the previous read retires only after the
                # next ready rendezvous. From the second iteration onward this
                # leaves one fewer prefetched group than immediate refill.
                issued=min(count,stages+k if mode!="deferred" or k==0 else stages+k-1)
                tail=issued-k-1 if keep is None else keep
                ops.append(["wait",tail])
            if ready: barrier(f"ready{k}")
            if mode=="deferred" and k>0 and k-1+stages<count: access(k-1+stages,False)
            access(k,True)
            if mode!="deferred" and k+stages<count:
                if release: barrier(f"consumed{k}")
                access(k+stages,False)
        if mode!="synchronous": ops.append(["wait",0])
        threads.append(ops)
    return {"capacity_words":stages*tile.slots,"threads":threads,"barriers":groups}
