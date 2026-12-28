from f4 import test, cfval
from lam import *
import pickle, sympy as sp
from collections import Counter
C=pickle.load(open('census3.pkl','rb'))
# verify F4 larger range and defect
ok=0; tot=0; units=Counter()
def Jtor(m): return J(((1,0),(m,1)))
keys={}
for n in range(2,40):
    for x in range(0,n):
        y=n-1-x
        A=[n,1,x,y,1,n]; B=[n+1,y,1,x,n+1]
        s,a=cfval(A); _,b=cfval(B)
        if s>=3000 and n>22: continue
        r=test(A,B); tot+=1
        if isinstance(r,tuple):
            ok+=1; _,s,aa,bb=r; l=lam_of(s,aa,bb)
            t=Jtor(n+1); units[(unit(l,prime(t)) is not None, unit(l,t) is not None)]+=1
            if s<3000: keys[(s,norm(Jon(aa,s)))]=(n,x)
print('F4 JS',ok,'/',tot,' defect mirror-torus T(2,n+1) / direct:',units)
cnt=Counter()
for key,L in C.items():
    gold=any(r['gold'] for r in L); fam=any(r['fam'] for r in L)
    cnt[('gold' if gold else 'nong', 'F123' if fam else '-', 'F4' if key in keys else '-')]+=1
print(cnt)
n,x=sp.symbols('n x'); y=n-1-x
def cfs(c):
    p,q=sp.Integer(1),sp.Integer(0)
    for t in reversed(c): p,q=sp.expand(t*p+q),p
    return p,q
S,A=cfs([n,1,x,y,1,n]); S2,B=cfs([n+1,y,1,x,n+1])
print('s =',sp.factor(S),' check same s:',sp.expand(S-S2)==0); print('a=',sp.factor(A),' b=',sp.factor(B), ' a-b=',sp.factor(A-B))
