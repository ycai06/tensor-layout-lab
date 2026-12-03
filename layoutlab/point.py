"""Concrete replay for a single coordinate with bounded memory.

Reconstruct a predecessor at each stage and check the defining forward
relation. A masked tile or pad has no predecessor. Independent exhaustive
forward materialization remains the primary oracle on small boxes.
"""
from dataclasses import dataclass
from math import prod

from .oracle import expr, mask_value


@dataclass(frozen=True)
class Transition:
    op: str
    before: tuple
    after: tuple
    args: tuple


def in_box(point, shape):
    return (len(point)==len(shape) and
            all(type(i) is int and 0<=i<n for i,n in zip(point,shape)))


def replace(point, axis, count, *values):
    return point[:axis]+tuple(values)+point[axis+count:]


def plan(view, params):
    shape = tuple(expr(dim,params) for dim in view["shape"])
    if not shape or any(n<=0 for n in shape): raise ValueError("Invalid root shape")
    root = shape
    steps = []
    for ins in view.get("ops",[]):
        op = ins["op"]
        before = shape
        if op=="mask":
            args=(ins["predicate"],params)
        elif op=="permute":
            order = tuple(ins["order"])
            if sorted(order)!=list(range(len(shape))): raise ValueError("Invalid permutation")
            shape = tuple(shape[i] for i in order)
            args = order
        else:
            axis = ins["axis"]
            if type(axis) is not int or not 0<=axis<len(shape): raise ValueError("Invalid axis")
            n = shape[axis]
            if op=="tile":
                size = ins["size"]
                if size<=0: raise ValueError("Invalid tile")
                shape = replace(shape,axis,1,-(-n//size),size)
                args = axis,size
            elif op=="merge":
                if axis+1>=len(shape): raise ValueError("Missing adjacent axis")
                shape = replace(shape,axis,2,n*shape[axis+1])
                args = (axis,)
            elif op=="pad":
                left,right=(expr(ins[k],params) for k in ("left","right"))
                if min(left,right)<0: raise ValueError("Invalid pad")
                shape = replace(shape,axis,1,n+left+right)
                args = axis,left
            elif op=="slice":
                start,delta,count=(expr(ins[k],params) for k in ("start","step","count"))
                stop=start+(count-1)*delta
                if not delta or count<1 or min(start,stop)<0 or max(start,stop)>=n:
                    raise ValueError("Invalid slice")
                shape = replace(shape,axis,1,count)
                args = axis,start,delta
            elif op=="broadcast":
                size=expr(ins["size"],params)
                if size<=0 or n!=1: raise ValueError("Invalid broadcast")
                shape=replace(shape,axis,1,size)
                args=(axis,)
            elif op=="swizzle":
                src,bits=ins["source"],ins["bits"]
                if src==axis or not 0<=src<len(shape) or not 1<=bits<=32 or n%(2**bits):
                    raise ValueError("Invalid swizzle")
                args = axis,src,(1<<bits)-1
            else:
                raise ValueError(f"Unknown stage {op}")
        steps.append(Transition(op,before,shape,args))
    return root,shape,steps


def predecessor(step, dest):
    op,args = step.op,step.args
    if op=="permute":
        by_axis=dict(zip(args,dest,strict=True))
        return tuple(by_axis[k] for k in range(len(dest)))
    a=args[0]
    x=dest[a]
    if op=="tile":
        return replace(dest,a,2,x*args[1]+dest[a+1])
    if op=="merge":
        return replace(dest,a,1,*divmod(x,step.before[a+1]))
    if op=="pad":
        return replace(dest,a,1,x-args[1])
    if op=="slice":
        return replace(dest,a,1,args[1]+x*args[2])
    if op=="broadcast":
        return replace(dest,a,1,0)
    return replace(dest,a,1,x^(dest[args[1]]&args[2]))


def forward_accepts(step, source, dest):
    op,args=step.op,step.args
    if op=="permute":
        return tuple(source[k] for k in args)==dest
    a=args[0]
    x=source[a]
    if op=="tile":
        target=replace(source,a,1,*divmod(x,args[1]))
    elif op=="merge":
        target=replace(source,a,2,x*step.before[a+1]+source[a+1])
    elif op=="slice":
        q,r=divmod(x-args[1],args[2])
        if r: return False
        target=replace(source,a,1,q)
    elif op=="broadcast":
        target=replace(source,a,1,dest[a])
    elif op=="pad":
        target=replace(source,a,1,x+args[1])
    else:
        target=replace(source,a,1,x^(source[args[1]]&args[2]))
    return target==dest


class PointView:
    def __init__(self, view, params):
        root,self.shape,self.steps=plan(view,params)
        self.strides=(tuple(expr(s,params) for s in view["strides"]) if "strides" in view
                      else tuple(prod(root[i+1:]) for i in range(len(root))))
        if len(self.strides)!=len(root): raise ValueError("Invalid strides")
        self.offset=expr(view.get("offset",0),params)
        self.storage=view.get("storage","tensor")

    def read(self,index):
        dest=tuple(index)
        if not in_box(dest,self.shape): raise ValueError("Index outside logical output box")
        for step in reversed(self.steps):
            if step.op=="mask":
                pred,params=step.args
                if not mask_value(pred,params,dest): return None
                continue
            src=predecessor(step,dest)
            if not in_box(src,step.before):
                # Only padding and tail tiles have missing predecessors. Check
                # the exact gap directly in the output coordinate system.
                a=step.args[0]
                if step.op=="pad" and not step.args[1]<=dest[a]<step.args[1]+step.before[a]:
                    return None
                if step.op=="tile" and (dest[a],dest[a+1])>=divmod(step.before[a],step.args[1]):
                    return None
                raise ValueError("Unexpected out-of-box predecessor")
            if not forward_accepts(step,src,dest):
                raise ValueError("Reconstructed predecessor violates the forward relation")
            dest=src
        return self.storage,self.offset+sum(i*s for i,s in zip(dest,self.strides,strict=True))
