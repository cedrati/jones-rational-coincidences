from mylib import *
import random
random.seed(20261228)
def check(p,q):
    c,lo=J_noteA(p,q)
    if sum(c)<0: c=[-x for x in c]
    assert sum(c)==p
    ks=[i for i,x in enumerate(c) if x]; m,M=ks[0],ks[-1]
    C2=sum((2*i-(m+M))*x for i,x in enumerate(c))   # = 2*C
    qb=pow(q,-1,p)
    cs=sum(rcf(p,q))
    return C2==2*(q+qb-p), M-m==2*cs
n=0;bad=[]
for p in range(3,301,2):
    for q in range(1,p):
        if gcd(p,q)==1:
            n+=1; r=check(p,q)
            if not all(r): bad.append((p,q,r))
for _ in range(3000):
    p=random.randrange(301,40000)|1
    q=random.randrange(1,p)
    if gcd(p,q)!=1: continue
    n+=1; r=check(p,q)
    if not all(r): bad.append((p,q,r))
print('knots tested',n,'failures',len(bad),bad[:5])
# also even p (2-component links)? just report
bad2=0;n2=0
for p in range(4,120,2):
    for q in range(1,p):
        if gcd(p,q)==1:
            n2+=1; r=check(p,q); bad2+= not all(r)
print('even p (links) tested',n2,'failures',bad2)
