"""Step 0 (no labels): worlds of the parent fractions c/q, 3<=c<=CMAX, gcd(c,q)=1 (knots and links).
Unit = world K=(b,n,kappa). Its parents = fractions mapping to K; its 'determinant' cmin = smallest c.
Output units.pkl: dict K -> dict(b,n,cmin,parents=[(c,q)])."""
import pickle,sys
from math import gcd
from kappa import key
CMAX=int(sys.argv[1]) if len(sys.argv)>1 else 60
U={}
for c in range(3,CMAX+1):
    for q in range(1,c):
        if gcd(c,q)>1:continue
        d=pow(-q,-1,c);x=(-q,(-q*d-1)//c,c,d);K=key(x,(d,x[1],c,-q))
        if K is None:continue
        u=U.setdefault(K,dict(b=K[0],n=K[1],cmin=c,parents=[]));u['parents'].append((c,q))
pickle.dump(U,open('units.pkl','wb'))
from collections import Counter
print('worlds',len(U),' odd b:',sum(K[0]%2 for K in U),' proper(cmin==b):',sum(u['cmin']==u['b'] for u in U.values()))
print('cmin<=31:',sum(u['cmin']<=31 for u in U.values()),' 31<cmin<=60:',sum(31<u['cmin']<=60 for u in U.values()))
print('b distribution of improper worlds (cmin!=b):',sorted(Counter(u['b'] for u in U.values() if u['cmin']!=u['b']).items())[:40])
