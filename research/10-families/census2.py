import sys,pickle; sys.path.insert(0,'/home/claude/note50_doree')
from lib import *
from math import gcd
from collections import Counter,defaultdict
SMAX=int(sys.argv[1])
def Jtor(m):
    M=rho(((1,0),(m,1))) if m!=0 else ID
    return add(M[1][0],mul(DEL,M[1][1]),-1)
TOR={}
for m in range(-200,201):
    t=Jtor(m); TOR.setdefault(norm(t),m); TOR.setdefault(norm(prime(t)),('mir',m))
key=lambda P: tuple(sorted(P.items()))
C=Counter(); nontor=[]; allpairs=[]
for s in range(3,SMAX):
    units=[a for a in range(1,s) if gcd(a,s)==1]
    R={a:rho(gam(a,s)) for a in units}
    H=defaultdict(list)
    for b in units: H[key(R[b][1][0])].append(b)
    for a in units:
        M=R[a]; J=add(M[1][0],mul(DEL,M[1][1]),-1)
        for b in H.get(key(sc(J,1,1)),[]):
            gold=(a*a+a-1)%s==0 and b==a-1
            top=add(M[0][0],mul(DEL,M[0][1]),-1)
            lam=add(top,sc(R[b][0][0],1,-1),-1)
            t=TOR.get(norm(lam))
            allpairs.append((s,a,b,t,len(lam)))
            C[(gold, t is not None)]+=1
            if t is None: nontor.append((s,a,b,norm(lam)))
print(C)
print(len(nontor)); print(nontor[:15])
pickle.dump(allpairs,open('pairs%d.pkl'%SMAX,'wb'))
