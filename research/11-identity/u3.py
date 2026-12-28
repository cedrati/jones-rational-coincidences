import sys
sys.argv=['x']
from lam import *
import random
from collections import defaultdict
Zm=[[ONE,sc(DEL,-1)],[sc(DEL,-1),{0:-1}]]
def tau(g):
    K=mm(rho(g),Zm); return add(K[0][0],K[1][1])
import sympy as sp
u=sp.symbols('u')
def P(g):
    t=tau(g); T=sum(v*u**e for e,v in t.items()); return sp.expand(sp.cancel(T/(u**2-1+u**-2)))
D=defaultdict(set)
random.seed(3)
for it in range(400):
    s=random.randint(2,120); a=random.randint(1,s-1)
    if gcd(a,s)!=1: continue
    g=gam(a,s); t=g[0][0]-g[1][1]
    if abs(t)<=8: D[t].add(P(g))
for t in sorted(D): print(t,len(D[t]),list(D[t])[:3])
def q(n): return sp.expand(sp.cancel((u**n-u**-n)/(u-1/u))) if n else 0
ok=bad=0; badl=[]
random.seed(7)
for it in range(500):
    s=random.randint(2,200); a=random.randint(1,s-1)
    if gcd(a,s)!=1: continue
    g=gam(a,s); (A,B),(C,Dd)=g; t=A-Dd
    if t==0: continue
    f=gcd(gcd(B,C),A+Dd)
    if sp.expand(P(g)-q(f)*q(t//f))==0: ok+=1
    else: bad+=1; badl.append((g,t,f,P(g)))
print('P=[f][t/f]:',ok,bad,badl[:4])
