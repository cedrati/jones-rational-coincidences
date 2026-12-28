from omega import *
from collections import Counter
C=Counter()
for p in range(3,400,2):
    for q in range(1,p):
        if gcd(p,q)!=1: continue
        qb=pow(q,-1,p)
        X=12*p*ded_fast(q,p)-(q+qb)
        assert X%p==0; X//=p
        a=cf(q,p)[1:]   # q/p=[0;a1..an]
        alt=sum(v*(-1)**i for i,v in enumerate(a))
        C[(X-alt, len(a)%2)]+=1
print(C)
