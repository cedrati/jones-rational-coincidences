import flint
from fractions import Fraction as F
def q(x):
    x=F(x); return flint.fmpq(x.numerator,x.denominator)
def exact_fit(rows,y,names):
    """returns (ok, solution dict with free params=0)"""
    m=len(rows); n=len(rows[0])
    A=flint.fmpq_mat(m,n+1,[q(v) for r,t in zip(rows,y) for v in list(r)+[t]])
    R,rank=A.rref()
    # find pivots
    piv=[];i=0
    for j in range(n+1):
        if i<m and R[i,j]!=0: piv.append(j); i+=1
    if n in piv: return False,None
    sol={}
    for i,j in enumerate(piv): sol[names[j]]=R[i,n]
    return True,{k:v for k,v in sol.items() if v!=0}
