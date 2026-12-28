from lam import *
import random
Zm=[[ONE,sc(DEL,-1)],[sc(DEL,-1),{0:-1}]]
def tau(g):
    K=mm(rho(g),Zm); return add(K[0][0],K[1][1])
def divide(p,q):
    import sympy as sp
    u=sp.symbols('u'); P=sum(v*u**e for e,v in p.items()); Q=sum(v*u**e for e,v in q.items())
    r=sp.cancel(P/Q); return r
random.seed(1); ok=0; bad=0
import sympy as sp
for it in range(300):
    s=random.randint(2,400); a=random.randint(1,s-1)
    if gcd(a,s)!=1: continue
    g=gam(a,s); t=tau(g)
    lhs=mul(t,J(g)); rhs=mul(N6,rho(M(g,bar(g)))[1][0])
    # full vector: tau*rho(g)w- = N6(rho(g gbar)-I)e1
    R=rho(g); vw=[add(R[i][0],mul(DEL,R[i][1]),-1) for i in range(2)]
    Q=rho(M(g,bar(g)))
    v1=[mul(t,vw[0]),mul(t,vw[1])]; v2=[mul(N6,add(Q[0][0],ONE,-1)),mul(N6,Q[1][0])]
    if v1==v2: ok+=1
    else: bad+=1
print('Theorem U vector check',ok,bad)
u=sp.symbols('u')
for g in [gam(2,5),gam(3,7),gam(5,13),gam(4,9),gam(7,30),gam(10,33)]:
    tw=g[0][0]-g[1][1]
    print(g,'tw',tw, sp.factor(divide(tau(g),N6)))
