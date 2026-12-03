"""Check the exact two-axis criterion against literal address enumeration."""
from collections import Counter
from itertools import product
import json
from layoutlab.rectangle import collision


def audit():
    counts=Counter()
    for h,w,a,b in product(range(1,9),range(1,9),range(-12,13),range(-12,13)):
        offsets=set()
        for i,j in product(range(h),range(w)): offsets.add(i*a+j*b)
        witness=collision(h,w,a,b)
        actual=len(offsets)<h*w
        if (witness is not None)!=actual: raise AssertionError((h,w,a,b,witness))
        counts["coordinates"]+=h*w
        counts["colliding" if actual else "injective"]+=1
        if witness:
            (i,j),(k,l)=witness
            assert (i,j)!=(k,l) and i*a+j*b==k*a+l*b
            assert 0<=min(i,k)<=max(i,k)<h and 0<=min(j,l)<=max(j,l)<w
    huge=10**100
    assert collision(huge,huge,huge,-1) is None
    assert collision(huge,huge,huge-1,-1) is not None
    return {"extent_range":[1,8],"signed_stride_range":[-12,12],**counts,"large_integer_digits":101}


if __name__=="__main__": print(json.dumps(audit(),indent=2))
