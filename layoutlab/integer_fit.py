"""Incremental integer solutions to dense linear equations, with unimodular coordinates."""
def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def identity(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def bezout(a,b):
    x,y=abs(a),abs(b)
    u,v,uu,vv=1,0,0,1
    while y:
        q,r=divmod(x,y)
        x,y=y,r
        u,uu=uu,u-q*uu
        v,vv=vv,v-q*vv
    return x,(-u if a<0 else u),(-v if b<0 else v)


class IntegralFit:
    """Write the original unknown vector as V*y; W maps it back to y."""
    def __init__(self,dimension):
        self.dimension=dimension
        self.V=identity(dimension)
        self.W=identity(dimension)
        self.fixed=[]
        self.obstruction=None

    def family(self):
        n=len(self.fixed)
        return ([dot(row[:n],self.fixed) for row in self.V],
                [[row[j] for row in self.V] for j in range(n,self.dimension)])

    def restrict(self,equation,value):
        if self.obstruction is not None: raise ValueError("System is already inconsistent")
        k=len(self.fixed)
        direction=[dot(equation,col) for col in zip(*self.V)]
        delta=value-dot(direction[:k],self.fixed)
        for j in range(k+1,self.dimension):
            a,b=direction[k],direction[j]
            if b==0: continue
            g,u,v=bezout(a,b)
            # The column matrix [[u,-b/g],[v,a/g]] has determinant one.
            for row in self.V:
                x,y=row[k],row[j]
                row[k],row[j]=u*x+v*y,(-b//g)*x+(a//g)*y
            x,y=self.W[k],self.W[j]
            self.W[k]=[(a//g)*m+(b//g)*n for m,n in zip(x,y,strict=True)]
            self.W[j]=[-v*m+u*n for m,n in zip(x,y,strict=True)]
            direction[k],direction[j]=g,0
        pivot=direction[k] if k<self.dimension else 0
        if pivot<0:
            for row in self.V: row[k]=-row[k]
            self.W[k]=[-v for v in self.W[k]]
            pivot=-pivot
        if pivot==0 and delta==0:
            return "redundant"
        if not pivot or delta%pivot:
            self.obstruction={"pivot":pivot,"required":delta,"kind":"inconsistent" if not pivot else "nonintegral"}
            return self.obstruction["kind"]
        self.fixed.append(delta//pivot)
        return "restricted"

    def certificate(self):
        return {"V":self.V,"W":self.W,"fixed":self.fixed,"obstruction":self.obstruction}


def check_certificate(rows,values,cert,n):
    """Check the final matrices directly, independently of elimination history.

    Rows before the final obstruction have a positive diagonal pivot and zero
    entries above that diagonal. The integral coordinates they force are unique.
    """
    V,W,fixed,obstruction=(cert[k] for k in ("V","W","fixed","obstruction"))
    if any(len(m)!=n or any(len(r)!=n or any(type(x) is not int for x in r) for r in m) for m in (V,W)):
        return False
    if len(rows)!=len(values) or len(fixed)>n or len(rows)!=len(fixed)+int(obstruction is not None):
        return False
    if any(len(r)!=n for r in rows): return False
    if [[dot(r,c) for c in zip(*W)] for r in V]!=identity(n): return False
    if [[dot(r,c) for c in zip(*V)] for r in W]!=identity(n): return False
    for k,(r,value) in enumerate(zip(rows,values,strict=True)):
        transformed=[dot(r,c) for c in zip(*V)]
        pivot=transformed[k] if k<n else 0
        delta=value-dot(transformed[:k],fixed[:k])
        if any(transformed[k+1:]): return False
        if k<len(fixed):
            if type(fixed[k]) is not int or pivot<=0 or pivot*fixed[k]!=delta: return False
        else:
            if pivot<0 or (pivot==0 and delta==0) or (pivot and delta%pivot==0): return False
            if obstruction!={"pivot":pivot,"required":delta,"kind":"inconsistent" if not pivot else "nonintegral"}:
                return False
    return True
