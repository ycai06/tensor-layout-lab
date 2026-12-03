"""Independent per-thread expected byte transactions for four tensor layouts."""
from dataclasses import dataclass
import z3

from .ptx import Event, Pointer, Trace, bits, resize, source_memory, word_at

ENTRIES = ("transpose_causal","xor_gather","column_halo","copy_quads")
VARIANTS = {"transpose_causal":{"top_left"}, "xor_gather":{"plain_column"},
            "column_halo":{"zero_halo"},"copy_quads":{"reversed_words"}}


@dataclass
class RowSpan:
    height: object
    pitch: object
    row: object
    column: object
    words: int

    def covers(self,event,allocation):
        # Mirrors contiguous_row_span in proofs/PtxBounds.v. Unsigned col bounds
        # use subtraction after checking pitch>=words, avoiding col+words wrapping.
        return z3.And(z3.UGE(self.height,1),z3.ULE(self.height,8192),
                      z3.UGE(self.pitch,self.words),z3.ULE(self.pitch,8192),
                      z3.ULT(self.row,self.height),z3.ULE(self.column,self.pitch-self.words),
                      1<=self.words<=4,event.width==4*self.words,
                      event.address.offset==4*(self.row*self.pitch+self.column),
                      allocation==4*self.height*self.pitch)


@dataclass
class Contract:
    variables: dict
    arguments: list
    special: dict
    domain: list
    traces: list
    capacities: dict
    spans: dict


def build(name,variant="original"):
    if name not in ENTRIES or (variant!="original" and variant not in VARIANTS[name]):
        raise ValueError("Unknown PTX layout or comparison variant")
    # Narrow declarations give each extended bit-vector an exact range even
    # before constraints on positive dimensions and launch geometry are applied.
    widths = dict(rows=13,cols=13,pitch=14,bx=8,by=10,tx=5,ty=2)
    v = {key:z3.BitVec(key,width) for key,width in widths.items()}
    rows,cols,pitch = [resize(v[key],64) for key in ("rows","cols","pitch")]
    # Independently form logical coordinates by concatenating tile and lane bits.
    r = resize(z3.Concat(v["by"],v["ty"]),64)
    c = resize(z3.Concat(v["bx"],v["tx"]),64)
    extent = cols+2 if name=="column_halo" else (z3.LShR(cols,2) if name=="copy_quads" else cols)
    domain = [z3.UGE(rows,1),z3.ULE(rows,4096),z3.UGE(cols,1),z3.ULE(cols,4096),
              z3.UGE(pitch,cols),z3.ULE(pitch,8192),
              z3.ULT(resize(v["by"],64)*4,rows),z3.ULT(resize(v["bx"],64)*32,extent)]
    special = {"%ntid.x":bits(32,32),"%ntid.y":bits(4,32)}
    for axis in "xy":
        special[f"%ctaid.{axis}"] = resize(v[f"b{axis}"],32)
        special[f"%tid.{axis}"] = resize(v[f"t{axis}"],32)
    args = [Pointer("src",bits(0,64)),Pointer("dst",bits(0,64)),
            *(resize(v[key],32) for key in ("rows","cols","pitch"))]
    live = z3.And(z3.ULT(r,rows),z3.ULT(c,extent))
    source_col, dest_index, lanes = c, r*extent+c, 1
    if name=="transpose_causal":
        cutoff = z3.ULE(c,r) if variant=="top_left" else z3.ULE(c+rows,r+cols)
        live = z3.And(live,cutoff)
        dest_index = c*rows+r
    elif name=="xor_gather":
        domain.append((pitch & 7)==0)
        if variant!="plain_column":
            # View the column as fixed high bits followed by a swizzled 3-bit field.
            source_col = z3.Concat(z3.Extract(63,3,c),z3.Extract(2,0,c)^z3.Extract(2,0,r))
    elif name=="copy_quads":
        domain.extend([(pitch & 3)==0,(cols & 3)==0])
        source_col, dest_index, lanes = 4*c, r*cols+4*c, 4
    else:
        source_col = c-1
    src = Pointer("src",4*(r*pitch+source_col),True)
    dst = Pointer("dst",4*dest_index,True)
    words = tuple(word_at(source_memory("src"),src.offset+4*i) for i in range(lanes))
    copy = (Event("read",src,words),Event("write",dst,words[::-1] if variant=="reversed_words" else words))
    traces = [Trace(z3.Not(live),())]
    if name=="column_halo":
        interior = z3.And(z3.UGE(c,1),z3.ULE(c,cols))
        fill = 0 if variant=="zero_halo" else 0xa5a5a5a5
        traces += [Trace(z3.And(live,interior),copy),
                   Trace(z3.And(live,z3.Not(interior)),(Event("write",dst,(bits(fill,32),)),))]
    else:
        traces.append(Trace(live,copy))
    capacities = {"src":4*rows*pitch,"dst":4*rows*(cols+2 if name=="column_halo" else cols)}
    dst_width = cols+2 if name=="column_halo" else cols
    spans = {"src":RowSpan(rows,pitch,r,source_col,lanes),
             "dst":RowSpan(rows,dst_width,r,4*c if lanes==4 else c,lanes)}
    if name=="transpose_causal":
        spans["dst"] = RowSpan(cols,rows,c,r,1)
    return Contract(v,args,special,domain,traces,capacities,spans)
