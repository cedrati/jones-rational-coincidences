"""One-parameter families of Jones twins: vary digit i of CF(p/q1) and digit j of CF(p/q2) by the same t.
A pair is 'in a family' if for some (i,j) and direction s=+1 or -1 the shifted pairs are twins for t=1..4
(exact Jones polynomials)."""
import sys, pickle
from fractions import Fraction
from census_keys import pairs, key
from jl import jones, norm
from math import gcd
def val(A):
    x=Fraction(A[-1])
    for a in reversed(A[:-1]): x=a+1/x
    return x.numerator,x.denominator
def cfd(p,q):
    r=[]
    while q:r.append(p//q);p,q=q,p%q
    return r
JC={}
def J(p,q):
    k=(p,q%p)
    if k not in JC: JC[k]=norm(jones(p,q%p))
    return JC[k]
def twins(p,a,b):
    return key(p,a)==key(p,b) and J(p,a)==J(p,b)
def families(p,q1,q2,T=4):
    out=[]
    WA=[cfd(p,q1)];WB=[cfd(p,q2)]
    WA.append(WA[0][:-1]+[WA[0][-1]-1,1]);WB.append(WB[0][:-1]+[WB[0][-1]-1,1])
    for A in WA:
     for B in WB:
      for i in range(len(A)):
        for j in range(len(B)):
            for s,s2 in ((1,1),(-1,-1),(1,-1),(-1,1)):
                okk=True
                for t in range(1,T+1):
                    A2=list(A);A2[i]+=s*t;B2=list(B);B2[j]+=s2*t
                    if min(A2)<1 or min(B2)<1: okk=False;break
                    pa,qa=val(A2);pb,qb=val(B2)
                    if pa!=pb or pa<3 or pa%2==0 or not twins(pa,qa,qb): okk=False;break
                if okk: out.append((tuple(A),tuple(B),i,j,s,s2))
    return out
if __name__=="__main__":
    lo,hi=int(sys.argv[1]),int(sys.argv[2])
    res=[]
    for p,a,b in pairs():
        if not(lo<=p<hi): continue
        q1=a%p; q2=b%p   # negative b = mirror: p/(-|b|) = p/(p-|b|)
        f=families(p,q1,q2)
        res.append(((p,a,b),f))
        if len(JC)>200000: JC.clear()
    pickle.dump(res,open(f'fam_{lo}_{hi}.pkl','wb'))
    n=len(res); m=sum(1 for _,f in res if f)
    print(lo,hi,"pairs",n,"in family",m)
