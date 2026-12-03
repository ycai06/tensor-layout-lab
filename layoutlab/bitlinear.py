"""Finite affine maps on packed bits and independently checkable certificates.

Columns store the output pattern contributed by a single input bit. All sums
are XOR. Ordinary integer addition is represented only when a caller proves
that the bit fields being combined cannot generate carries.
"""
from dataclasses import dataclass


def fits(value,width):
    return type(value) is int and value>=0 and value.bit_length()<=width


@dataclass(frozen=True)
class BitMap:
    output_bits: int
    columns: tuple[int,...]
    offset: int=0

    def __post_init__(self):
        object.__setattr__(self,"columns",tuple(self.columns))
        if type(self.output_bits) is not int or self.output_bits<0:
            raise ValueError("Output width must be a nonnegative integer")
        if not all(fits(x,self.output_bits) for x in (*self.columns,self.offset)):
            raise ValueError("Output pattern outside declared width")

    @property
    def input_bits(self):
        return len(self.columns)

    def apply(self,x):
        if not fits(x,self.input_bits): raise ValueError("Input outside declared width")
        out=self.offset
        while x:
            bit=x & -x
            out^=self.columns[bit.bit_length()-1]
            x^=bit
        return out

    def then(self,following):
        if self.output_bits!=following.input_bits: raise ValueError("Incompatible map widths")
        cols=tuple(following.apply(c)^following.offset for c in self.columns)
        return BitMap(following.output_bits,cols,following.apply(self.offset))

    def describe(self):
        return {"output_bits":self.output_bits,"columns":list(self.columns),"offset":self.offset}

    @classmethod
    def parse(cls,obj):
        if not isinstance(obj,dict) or set(obj)!={"output_bits","columns","offset"} or not isinstance(obj["columns"],list):
            raise ValueError("Expected output_bits, columns and offset")
        return cls(obj["output_bits"],tuple(obj["columns"]),obj["offset"])


class Elimination:
    """Maintain pivots and the input combinations that produced them."""
    def __init__(self,transform):
        self.pivots={}
        self.kernel=[]
        for j,col in enumerate(transform.columns):
            residual,combination=self.reduce(col)
            combination ^= 1<<j
            if residual:
                self.pivots[residual.bit_length()-1]=residual,combination
            else:
                self.kernel.append(combination)

    def reduce(self,value):
        combination=0
        for k in sorted(self.pivots,reverse=True):
            if value & (1<<k):
                vec,choice=self.pivots[k]
                value ^= vec
                combination ^= choice
        return value,combination


def certificate(transform):
    basis=Elimination(transform)
    decomposition=[basis.reduce(1<<i) for i in range(transform.output_bits)]
    # This projection discards every non-pivot component. On the image it
    # chooses a genuine preimage. It is linear even outside the image.
    project=BitMap(transform.input_bits,tuple(choice for _,choice in decomposition))
    inverse=BitMap(project.output_bits,project.columns,project.apply(transform.offset))
    if basis.kernel:
        inj={"collision":[0,basis.kernel[0]]}
    else:
        inj={"left_inverse":inverse.describe()}
    missing=next((i for i,(residual,_) in enumerate(decomposition) if residual),None)
    if missing is None:
        surj={"right_inverse":inverse.describe()}
    else:
        witness=decomposition[missing][0] & -decomposition[missing][0]
        normal=sum(1<<i for i,(v,_) in enumerate(decomposition) if v&witness)
        surj={"missing":transform.offset^(1<<missing),"annihilator":normal}
    # A rank lower bound selects independent columns via a left inverse.
    # An upper bound expresses every column using just those basis columns.
    dependent={k.bit_length()-1 for k in basis.kernel}
    independent=[i for i in range(transform.input_bits) if i not in dependent]
    sub=BitMap(transform.output_bits,tuple(transform.columns[i] for i in independent))
    subbasis=Elimination(sub)
    decode=BitMap(len(independent),tuple(subbasis.reduce(1<<i)[1] for i in range(transform.output_bits)))
    coordinates=[subbasis.reduce(col)[1] for col in transform.columns]
    return {"rank":len(independent),"independent":independent,"decode":decode.describe(),
            "coordinates":coordinates,"injectivity":inj,"surjectivity":surj}


def verify_certificate(transform,proof):
    """Replay using basis-vector evaluations, without Gaussian elimination."""
    try:
        rank=proof["rank"]
        indices=proof["independent"]
        if type(rank) is not int or not 0<=rank<=min(transform.input_bits,transform.output_bits): return False
        if not isinstance(indices,list) or len(set(indices))!=rank or len(indices)!=rank: return False
        if any(type(i) is not int or not 0<=i<transform.input_bits for i in indices): return False
        sub=BitMap(transform.output_bits,tuple(transform.columns[i] for i in indices))
        dec=BitMap.parse(proof["decode"])
        if dec.input_bits!=transform.output_bits or dec.output_bits!=rank or dec.offset!=0: return False
        if any(dec.apply(c)!=1<<i for i,c in enumerate(sub.columns)): return False
        coords=proof["coordinates"]
        if len(coords)!=transform.input_bits or any(sub.apply(x)!=c for x,c in zip(coords,transform.columns)):
            return False
        inj,surj=proof["injectivity"],proof["surjectivity"]
        if rank==transform.input_bits:
            left=BitMap.parse(inj["left_inverse"])
            if left.output_bits!=transform.input_bits or left.input_bits!=transform.output_bits: return False
            if any(left.apply(transform.apply(x))!=x for x in [0,*(1<<j for j in range(transform.input_bits))]):
                return False
        else:
            x,y=inj["collision"]
            if x==y or transform.apply(x)!=transform.apply(y): return False
        if rank==transform.output_bits:
            right=BitMap.parse(surj["right_inverse"])
            if right.input_bits!=transform.output_bits or right.output_bits!=transform.input_bits: return False
            return all(transform.apply(right.apply(y))==y for y in [0,*(1<<j for j in range(transform.output_bits))])
        mask,target=surj["annihilator"],surj["missing"]
        return (fits(mask,transform.output_bits) and fits(target,transform.output_bits)
                and all((mask&c).bit_count()%2==0 for c in transform.columns)
                and ((mask&(target^transform.offset)).bit_count()%2==1))
    except (KeyError,ValueError,TypeError,IndexError):
        return False


def swizzle_map(width,bits,base,shift):
    if any(type(i) is not int for i in (width,bits,base,shift)):
        raise ValueError("Bit positions and widths must be integers")
    if min(width,bits,base)<0 or abs(shift)<bits or (bits and base+abs(shift)+bits>width):
        raise ValueError("Invalid or overlapping swizzle fields")
    source=base+max(shift,0)
    dest=base+max(-shift,0)
    columns=[1<<j for j in range(width)]
    for j in range(bits):
        columns[source+j] ^= 1<<(dest+j)
    return BitMap(width,tuple(columns))


def warp_read_degree(lane_words,banks=32):
    """Distinct 32-bit words per bank for a full warp's scalar shared read."""
    if lane_words.input_bits!=5 or type(banks) is not int or banks<1 or banks&(banks-1):
        raise ValueError("Expected five lane bits and a power-of-two bank count")
    mask=banks-1
    bank_map=BitMap(mask.bit_length(),tuple(x&mask for x in lane_words.columns),lane_words.offset&mask)
    word_rank=len(Elimination(lane_words).pivots)
    bank_rank=len(Elimination(bank_map).pivots)
    return {"word_rank":word_rank,"bank_rank":bank_rank,"distinct_words":2**word_rank,
            "active_banks":2**bank_rank,"distinct_words_per_active_bank":2**(word_rank-bank_rank)}
