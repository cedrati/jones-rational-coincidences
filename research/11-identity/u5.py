# checks: Theorem U (vector), polarized identity, tau^2 = N6 (tr Q - 2), N6 | tau  (exact Laurent arithmetic)
from lam import *
import random
Zm=[[ONE,sc(DEL,-1)],[sc(DEL,-1),{0:-1}]]
def tau(R):
    K=mm(R,Zm); return add(K[0][0],K[1][1])
def pdiv(p,q):
    # exact division of Laurent polys, returns quotient or None
    p=dict(p); out={}
    qm=max(q); qc=q[qm]
    while p:
        pm=max(p)
        if p[pm]%qc: return None
        c=p[pm]//qc; e=pm-qm; out[e]=c
        p=add(p,{k+e:c*v for k,v in q.items()},-1)
        if p and max(p)<min(q)+min(out)-50: return None
        if len(out)>5000: return None
    return out
random.seed(2); n=0; okU=okP=okT=okD=0
for it in range(400):
    s=random.randint(2,3000); a=random.randint(1,s-1)
    if gcd(a,s)!=1: continue
    s2=random.randint(2,3000); a2=random.randint(1,s2-1)
    if gcd(a2,s2)!=1: continue
    g=gam(a,s); h=gam(a2,s2)
    Rg=rho(g); Rh=rho(h); n+=1
    tg=tau(Rg); th=tau(Rh)
    Q=rho(M(g,bar(g)))
    # U lower: tau J = N6 Sigma(g gbar)
    Jg=add(Rg[1][0],mul(DEL,Rg[1][1]),-1); Jh=add(Rh[1][0],mul(DEL,Rh[1][1]),-1)
    okU+= mul(tg,Jg)==mul(N6,Q[1][0])
    # polarized: N6[Sig(g hbar)+Sig(h gbar)] = tau_g J(h) + tau_h J(g)
    l=mul(N6,add(rho(M(g,bar(h)))[1][0],rho(M(h,bar(g)))[1][0]))
    r=add(mul(tg,Jh),mul(th,Jg)); okP+= l==r
    okT+= mul(tg,tg)==mul(N6,add(add(Q[0][0],Q[1][1]),{0:-2}))
    q=pdiv(tg,N6); okD+= (q is not None and mul(q,N6)==tg and prime(q)==q and ev(q,1)==a-g[1][1])
print('n',n,'U',okU,'polar',okP,'tau^2',okT,'P Laurent palin P(1)=t',okD)
