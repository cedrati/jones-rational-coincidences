from e10 import *
from collections import defaultdict
B=9
small=[((a,b),(c,d)) for a,b,c,d in product(range(-B,B+1),repeat=4) if a*d-b*c==1]
def allrel(s,a,b,bound=40):
    ga=gam(a,s); gb=gam(b,s); res=set()
    for nm,f in ops.items():
        G=f(ga)
        for X in small:
            Y=M(inv(M(X,G)),gb)
            if mx(Y)<=bound: res.add((nm,X,Y))
    return res
for p in (3,4):
    sets=[allrel(*F3(p,k)) for k in (1,2,3,4)]
    common=set.intersection(*sets)
    print('F3 p',p,'common across k',len(common),sorted(common,key=lambda r:mx(r[1])+mx(r[2]))[:4])
    # also allow X common only
    Xc=defaultdict(set)
    for i,S in enumerate(sets):
        for nm,X,Y in S: Xc[(nm,X)].add(i)
    print('  X common:',[k for k,v in Xc.items() if len(v)==4][:6])
for s,a in [(11,3),(19,4),(29,5),(31,12),(55,7),(71,8)]:
    print('G',s,a,sorted(allrel(s,a,a-1,12),key=lambda r:mx(r[1])+mx(r[2]))[:3])
