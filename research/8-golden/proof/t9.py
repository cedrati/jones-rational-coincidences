from lib import *
from collections import Counter
C=Counter(); ex=[]
for s in range(5,1600):
    if s%3==0: continue
    for a in range(1,s):
        if gcd(a,s)!=1: continue
        ast=pow(a,-1,s)
        c=3*(ast-a)-s
        if c in (7,-7):
            Ja=Jon(a,s)
            res=[]
            for sh in (-3,3,-1,1):
                b=(a+sh)%s
                if gcd(b,s)==1:
                    r=unit(Ja,Sig(b,s)); rp=unit(Ja,prime(Sig(b,s)))
                    if r or rp: res.append((sh,r,rp))
            C[(c,tuple(x[0] for x in res))]+=1
            if not res and len(ex)<10: ex.append((s,a,c))
print(C); print(ex)
