"""Direct shuffle problems with shared senders, multicast and tensor transposes."""
from layoutlab.shuffle import Warp


def transpose(subgroup):
    if subgroup<1 or subgroup>32 or subgroup&(subgroup-1):
        raise ValueError("Expected a power-of-two subgroup of a warp")
    source=[];dest=[]
    for lane in range(32):
        block=lane//subgroup
        source.append(tuple(lane*subgroup+r for r in range(subgroup)))
        dest.append(tuple((block*subgroup+r)*subgroup+lane%subgroup for r in range(subgroup)))
    return Warp(tuple(source),tuple(dest))


def warp_cases():
    return {
        "receiver-contention": Warp(((0,1),(2,3),(),()),((3,),(),(0,2),(1,2))),
        "sender-deficit": Warp(((0,1,2),(0,1,2),(),(),()),((),(),(0,),(1,),(2,))),
        "replicated-choice": Warp(((0,2,3),(0,4,5),(2,)),((0,),(2,),(3,))),
        "broadcast":Warp(tuple((i,) for i in range(32)),tuple((0,) for _ in range(32))),
        "transpose2":transpose(2),"transpose4":transpose(4),"transpose8":transpose(8)}


def xor_rounds(subgroup):
    rounds=[]
    for delta in range(1,subgroup):
        offers=[s*subgroup+((s%subgroup)^delta) for s in range(32)]
        reads=[d^delta for d in range(32)]
        rounds.append({"offers":offers,"reads":reads})
    return rounds
