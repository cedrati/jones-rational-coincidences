import pickle
from lam import *
from collections import Counter
O=pickle.load(open('e2_600.pkl','rb'))
def identS(l,d):
    nl=norm(l); nlm=norm(prime(l)); r=[]
    for c in range(1,d):
        if gcd(c,d)!=1: continue
        k=norm(Sig(c,d))
        if k in (nl,nlm): r.append(c)
    return r
C=Counter(); ex=[]
for r in O:
    if r[4]==[]:
        s,a,b,d=r[:4]; l=lam_of(s,a,b)
        cs=identS(l,d)
        C[bool(cs)]+=1
        if cs and len(ex)<20: ex.append((s,a,b,d,cs,s%d,a%d,b%d))
print(C)
for e in ex: print(e)
