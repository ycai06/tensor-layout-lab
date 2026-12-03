"""Independent finite oracle. Move source cells FORWARD into the output box.

Missing cells denote masked reads. This module deliberately imports neither Z3
nor the symbolic layout compiler. It is intended for small differential tests.
"""
from itertools import product
from math import prod
from dataclasses import dataclass


class OracleLimit(ValueError):
    pass


@dataclass
class Table:
    shape: tuple[int,...]
    cells: dict

    def read(self, index):
        return self.cells.get(tuple(index))


def expr(value, params):
    if type(value) is int: return value
    if isinstance(value,str): return params[value]
    op, lhs, rhs = value
    a,b = expr(lhs,params),expr(rhs,params)
    return {"+":lambda: a+b,"-":lambda: a-b,"*":lambda: a*b}[op]()


def mask_value(node,params,index):
    if type(node) in (bool,int): return node
    if isinstance(node,str): return params[node]
    op,*args=node
    if op=="idx": return index[args[0]]
    if op=="not": return not mask_value(args[0],params,index)
    a,b=(mask_value(v,params,index) for v in args)
    if op=="and": return a and b
    if op=="or": return a or b
    if op=="=": return a==b
    if op=="<": return a<b
    if op=="<=": return a<=b
    if op=="+": return a+b
    if op=="-": return a-b
    if op=="*": return a*b
    if op=="div": return a//b
    if op=="mod": return a%b
    raise ValueError("Invalid mask expression")


def enumerate_view(spec,params,limit=65536):
    shape = tuple(expr(d,params) for d in spec["shape"])
    def check_size(dims):
        if any(n<=0 for n in dims):
            raise ValueError("Oracle requires positive axes")
        if prod(dims)>limit:
            raise OracleLimit(f"{dims} exceeds materialization limit")
    check_size(shape)
    strides = (tuple(expr(s,params) for s in spec["strides"]) if "strides" in spec
               else tuple(prod(shape[a+1:]) for a in range(len(shape))))
    offset = expr(spec.get("offset",0),params)
    cells = {index:(spec.get("storage","tensor"),offset+sum(s*i for s,i in zip(strides,index,strict=True)))
             for index in product(*(range(n) for n in shape))}
    for op in spec.get("ops",[]):
        kind = op["op"]
        dims = list(shape)
        if kind == "mask":
            cells={x:v for x,v in cells.items() if mask_value(op["predicate"],params,x)}
        elif kind == "permute":
            order = op["order"]
            if sorted(order) != list(range(len(shape))): raise ValueError("Invalid permutation")
            dims = [shape[i] for i in order]
            cells = {tuple(x[i] for i in order):v for x,v in cells.items()}
        else:
            a = op["axis"]
            if not 0<=a<len(shape): raise ValueError("Invalid axis")
            def substitute(x,replacement,count=1):
                return x[:a]+replacement+x[a+count:]
            if kind == "tile":
                size = op["size"]
                if size<1: raise ValueError("Invalid tile size")
                dims[a:a+1] = [(shape[a]+size-1)//size,size]
                cells = {substitute(x,divmod(x[a],size)):v for x,v in cells.items()}
            elif kind == "merge":
                dims[a:a+2] = [shape[a]*shape[a+1]]
                cells = {substitute(x,(x[a]*shape[a+1]+x[a+1],),2):v for x,v in cells.items()}
            elif kind == "pad":
                left,right=expr(op["left"],params),expr(op["right"],params)
                if min(left,right)<0: raise ValueError("Negative pad")
                dims[a] += left+right
                cells = {substitute(x,(x[a]+left,)):v for x,v in cells.items()}
            elif kind == "slice":
                start,step,count=(expr(op[k],params) for k in ("start","step","count"))
                if step==0 or count<=0 or not 0<=start<shape[a] or not 0<=start+step*(count-1)<shape[a]:
                    raise ValueError("Invalid slice")
                dims[a]=count
                cells={substitute(x,((x[a]-start)//step,)):v for x,v in cells.items()
                       if (x[a]-start)%step==0 and 0<=(x[a]-start)//step<count}
            elif kind == "broadcast":
                if shape[a]!=1: raise ValueError("Expected singleton")
                dims[a]=expr(op["size"],params)
                check_size(dims)
                cells={substitute(x,(y,)):v for x,v in cells.items() for y in range(dims[a])}
            elif kind == "swizzle":
                source,bits=op["source"],op["bits"]
                if not 0<=source<len(shape) or source==a or not 1<=bits<=32 or shape[a]%(1<<bits):
                    raise ValueError("Invalid swizzle")
                cells={substitute(x,(x[a]^(x[source]&((1<<bits)-1)),)):v for x,v in cells.items()}
            else:
                raise ValueError(f"Unknown operation: {kind}")
        shape=tuple(dims)
        check_size(shape)
    return Table(shape,cells)


def check_domain(spec, params):
    declared = spec.get("parameters",{})
    if set(params) != set(declared):
        raise ValueError("Parameter names differ from the declared domain")
    for name,(lo,hi) in declared.items():
        if type(params[name]) is not int or not (lo <= params[name] and (hi is None or params[name] <= hi)):
            raise ValueError("Witness lies outside parameter domain")
    for op,lhs,rhs in spec.get("where",[]):
        a,b = expr(lhs,params),expr(rhs,params)
        if not {"<": a<b, "<=": a<=b, "=": a==b}[op]:
            raise ValueError("Witness violates a parameter constraint")


def check_point(spec, params):
    check_domain(spec, params)
    action=spec["check"]
    if action=="reshape_view":
        from .reshape_oracle import enumerate_reshape
        return enumerate_reshape(spec,params)["possible"]
    if action=="paged_append":
        from .paged_oracle import reference
        return reference(spec,params)
    if action=="partition":
        from .partition_oracle import check_partition
        return check_partition(spec,params)
    if action.startswith("byte_"):
        from .footprint_oracle import check_footprint
        return check_footprint(spec,params)
    if action=="equivalent":
        left,right=(enumerate_view(spec[k],params) for k in ("left","right"))
        return left.shape==right.shape and left.cells==right.cells
    table=enumerate_view(spec["layout"],params)
    if action=="in_bounds":
        cap=expr(spec["capacity"],params)
        if cap<0: raise ValueError("Invalid capacity")
        return all(0<=addr<cap for _,addr in table.cells.values())
    if action=="injective":
        return len(set(table.cells.values()))==len(table.cells)
    raise ValueError("Invalid check")


def replay_view(layout,params):
    try:
        return enumerate_view(layout,params)
    except OracleLimit:
        from .point import PointView
        return PointView(layout,params)


def replay_refutation(spec,witness):
    """Check exact witness coordinates and values by forward materialization."""
    action=spec["check"]
    params=witness.get("parameters",{})
    if "left_rank" in witness and "parameters" not in witness:
        # Legacy rank witnesses use the box lower endpoints. Use lower endpoints for materialization.
        params={k:b[0] for k,b in spec.get("parameters",{}).items()}
    check_domain(spec, params)
    if action=="reshape_view":
        from .reshape import replay_reshape
        return replay_reshape(spec,witness)
    if action=="paged_append":
        from .paged_oracle import replay_paged
        return replay_paged(spec,witness)
    if action=="partition":
        from .partition_oracle import replay_partition
        return replay_partition(spec,witness)
    if action.startswith("byte_"):
        from .footprint_oracle import replay_footprint
        return replay_footprint(spec,witness)
    if action == "lowering":
        from .machine_oracle import replay_lowering
        return replay_lowering(spec,witness)
    left=replay_view(spec["left" if action=="equivalent" else "layout"],params)
    if action=="equivalent":
        right=replay_view(spec["right"],params)
        if "left_rank" in witness:
            return len(left.shape)==witness["left_rank"] and len(right.shape)==witness["right_rank"] and len(left.shape)!=len(right.shape)
        if "left_shape" in witness:
            return (list(left.shape)==witness["left_shape"] and list(right.shape)==witness["right_shape"]
                    and left.shape!=right.shape)
    def at(table, which):
        item=witness[which]
        idx=tuple(item["index"])
        if len(idx)!=len(table.shape) or not all(0<=i<n for i,n in zip(idx,table.shape)):
            raise ValueError("Index outside logical output box")
        observed=table.read(idx)
        expected=item["read"]
        if observed != (None if expected is None else (expected["storage"],expected["element"])):
            raise ValueError(f"Oracle disagrees with {which} read")
        return observed
    first=at(left,"first")
    if action=="equivalent":
        return left.shape==right.shape and witness["first"]["index"]==witness["second"]["index"] and first!=at(right,"second")
    if action=="injective":
        return first is not None and witness["first"]["index"]!=witness["second"]["index"] and first==at(left,"second")
    capacity=expr(spec["capacity"],params)
    return first is not None and capacity==witness["capacity"] and not 0<=first[1]<capacity
