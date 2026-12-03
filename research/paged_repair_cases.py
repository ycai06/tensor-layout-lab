"""Copy-on-write repairs where page- and token-level sharing lead to different costs."""
from research.paged_cases import cases


def inputs():
    pool=dict(frames=8,page_size=4,heads=2,dim=3,layout="HND",storage="combined")
    def row(f,first,length,append): return dict(pages=[f],first=first,length=length,append=append)
    def problem(name,rows,fresh):
        return name,dict(snapshot=dict(check="paged_append",pool=dict(pool),requests=rows),parameters={},fresh=fresh)
    return dict([
        problem("move-short-reader",[row(0,0,4,1),row(0,3,1,0)],[6]),
        problem("share-one-copy",[row(0,0,4,1),row(0,3,1,0),row(0,3,1,0)],[6]),
        problem("pack-independent-appends",[row(0,0,1,1),row(0,0,1,0),row(1,1,1,1),row(1,1,1,0)],[6]),
        problem("three-writers-one-lease",[row(1,0,1,1) for _ in range(3)],[6]),
        problem("three-writers-two-leases",[row(1,0,1,1) for _ in range(3)],[6,7]),
        ("separate-page",dict(snapshot=cases()["shared-full"],parameters={},fresh=[0])),
    ])
