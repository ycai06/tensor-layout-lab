"""Find and prove the least communication scope for a finite affine layout conversion."""
from dataclasses import dataclass
from math import prod

from .bitlinear import BitMap,Elimination,fits


SCOPES=("thread","warp","cta","unrestricted")


@dataclass(frozen=True)
class Distribution:
    shape: tuple
    widths: tuple  # register, lane, warp, CTA bits in ascending significance
    logical: BitMap

    def __post_init__(self):
        if not self.shape or any(type(n) is not int or n<=0 or n&(n-1) for n in self.shape):
            raise ValueError("Logical extents must be positive powers of two")
        if len(self.widths)!=4 or any(type(w) is not int or w<0 for w in self.widths):
            raise ValueError("Expected register, lane, warp and CTA widths")
        if sum(self.widths)!=self.logical.input_bits or prod(self.shape)!=1<<self.logical.output_bits:
            raise ValueError("Topology and logical shape do not match the bit map")

    def joint(self,scope):
        low=sum(self.widths[:SCOPES.index(scope)+1])
        bits=self.logical.output_bits
        cols=tuple(c if i<low else c|(1<<(bits+i-low)) for i,c in enumerate(self.logical.columns))
        return BitMap(bits+self.logical.input_bits-low,cols,self.logical.offset)

    def describe(self):
        return {"shape":list(self.shape),"widths":list(self.widths),"logical":self.logical.describe()}

    @classmethod
    def parse(cls,spec):
        if set(spec)!={"shape","widths","logical"}: raise ValueError("Unexpected distribution fields")
        return cls(tuple(spec["shape"]),tuple(spec["widths"]),BitMap.parse(spec["logical"]))


def compatible(src,dst):
    if src.shape!=dst.shape or src.widths[1:]!=dst.widths[1:]:
        raise ValueError("Conversions require matching logical axes and hardware topology")


def attempt(src,dst,scope):
    source,target=src.joint(scope),dst.joint(scope)
    basis=Elimination(source)
    preimages=[]
    for y in [0,*(1<<i for i in range(target.input_bits))]:
        wanted=target.apply(y)
        residual,preimage=basis.reduce(wanted^source.offset)
        if residual:
            bit=residual & -residual
            mask=sum(1<<i for i in range(source.output_bits) if basis.reduce(1<<i)[0]&bit)
            return {"scope":scope,"destination":y,"joint_target":wanted,"annihilator":mask}
        preimages.append(preimage)
    offset=preimages[0]
    route=BitMap(source.input_bits,tuple(x^offset for x in preimages[1:]),offset)
    return {"scope":scope,"route":route.describe()}


def find_route(src,dst):
    compatible(src,dst)
    attempts=[]
    for scope in SCOPES:
        item=attempt(src,dst,scope)
        attempts.append(item)
        if "route" in item:
            return {"minimum_scope":scope,"attempts":attempts}
    return {"minimum_scope":None,"attempts":attempts}


def verify_route(src,dst,proof):
    """Positive checks independently compare logical values and physical owners.

    A negative proof is a parity equation that holds for all source locations
    but fails at a concrete destination location. This excludes arbitrary
    routes, including nonlinear choices among replicated source values.
    """
    compatible(src,dst)
    try:
        claims=proof["attempts"]
        if not isinstance(claims,list) or not 1<=len(claims)<=len(SCOPES): return False
        for i,claim in enumerate(claims):
            scope=SCOPES[i]
            if claim["scope"]!=scope: return False
            low_s,low_d=sum(src.widths[:i+1]),sum(dst.widths[:i+1])
            if "route" in claim:
                route=BitMap.parse(claim["route"])
                if i!=len(claims)-1 or proof["minimum_scope"]!=scope: return False
                if (route.input_bits,route.output_bits)!=(dst.logical.input_bits,src.logical.input_bits): return False
                for p in [0,*(1<<j for j in range(route.input_bits))]:
                    x=route.apply(p)
                    if src.logical.apply(x)!=dst.logical.apply(p) or x>>low_s!=p>>low_d:
                        return False
                return True
            y,mask=claim["destination"],claim["annihilator"]
            if not fits(y,dst.logical.input_bits): return False
            out=src.logical.output_bits
            if not fits(mask,out+src.logical.input_bits-low_s): return False
            wanted=dst.logical.apply(y)|((y>>low_d)<<out)
            if claim["joint_target"]!=wanted: return False
            def parity(x):
                joint=src.logical.apply(x)|((x>>low_s)<<out)
                return (joint&mask).bit_count()%2
            common=parity(0)
            if any(parity(1<<j)!=common for j in range(src.logical.input_bits)): return False
            if (wanted&mask).bit_count()%2==common: return False
        return len(claims)==len(SCOPES) and proof["minimum_scope"] is None
    except (ValueError,TypeError,KeyError,IndexError):
        return False
