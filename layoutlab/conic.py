"""Exact phase-I simplex for nonnegative combinations of sparse polynomial columns."""
from fractions import Fraction


def axpy(row, source, coefficient):
    """Mutate row by adding a multiple of a different row."""
    if not coefficient: return
    for j,value in source.items():
        new = row.get(j,0) + coefficient*value
        if new: row[j] = new
        else: row.pop(j,None)


def coefficients(target, columns, pivot_limit=256):
    # Equality rows are indexed by monomial. Artificial variables initially
    # provide a nonnegative solution after orienting each RHS to be >= 0.
    monomials = sorted(set(target).union(*(set(p) for p in columns)))
    n = len(columns)
    rows, rhs, basic = [],[],[]
    cost = {}
    for i,m in enumerate(monomials):
        sign = -1 if target.get(m,0)<0 else 1
        row = {j:sign*p[m] for j,p in enumerate(columns) if m in p}
        axpy(cost,row,-1)
        row[n+i]=1
        rows.append(row)
        rhs.append(abs(target.get(m,0)))
        basic.append(n+i)
    # 'cost' is the reduced cost of minimizing the sum of artificial
    # variables. The RHS and basis stay feasible after each ratio test.
    for _ in range(pivot_limit+1):
        if all(v==0 or j<n for v,j in zip(rhs,basic,strict=True)):
            result = [Fraction(0)]*n
            for j,v in zip(basic,rhs,strict=True):
                if j<n: result[j]=Fraction(v)
            return result
        entering = min((j for j,c in cost.items() if c<0),default=None)
        if entering is None: return None
        # Bland's index rule resolves both entering and leaving ties.
        ratios = [(Fraction(b,row[entering]),basic[i],i) for i,(row,b) in enumerate(zip(rows,rhs,strict=True))
                  if row.get(entering,0)>0]
        if not ratios: raise ArithmeticError("unbounded phase-I objective")
        _,_,k = min(ratios)
        divisor = rows[k][entering]
        pivot = {j:Fraction(c,divisor) for j,c in rows[k].items()}
        value = Fraction(rhs[k],divisor)
        rows[k],rhs[k],basic[k]=pivot,value,entering
        for i,row in enumerate(rows):
            if i==k: continue
            factor = row.get(entering,0)
            if factor:
                axpy(row,pivot,-factor)
                rhs[i] -= factor*value
        axpy(cost,pivot,-cost[entering])
    return None   # no certificate found within the work budget
