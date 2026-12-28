import pickle
from lib import *
reps=pickle.load(open('reps.pkl','rb'))
from collections import Counter
cache={}
def jset(s):
    if s not in cache:
        S=set()
        for c in range(1,max(s,2)):
            if gcd(c,s)==1:
                J=Jon(c,s); S.add(norm(J)); S.add(norm(prime(J)))
        if s==1: S.add((1,))
        cache[s]=S
    return cache[s]
C=Counter(); ex=Counter()
for (s,x,y),(g,R) in sorted(reps.items()):
    if g: continue
    best=None
    for a,b in R:
        M=rho(gam(a,s)); M2=rho(gam(b,s))
        top=add(M[0][0],mul(DEL,M[0][1]),-1)
        lam=add(top,sc(M2[0][0],1,-1),-1)
        v=int(sum(lam.values()))
        isJ = 0<v<300 and norm(lam) in jset(v)
        cand=(not isJ, len(lam), v, norm(lam))
        if best is None or cand<best: best=cand
    C['lambda is a Jones poly' if not best[0] else 'not']+=1
    ex[(best[2],best[3][:13])]+=1
print(C); print(ex.most_common(12))
