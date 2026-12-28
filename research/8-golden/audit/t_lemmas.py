import sys, random
sys.path.insert(0,'/home/claude/note52_audit_doree')
from core import *
from math import gcd
import sympy as sp
random.seed(3)
u=sp.symbols('u'); d=u-1/u
Sm=sp.Matrix([[0,-1],[1,0]]); Tm=sp.Matrix([[u,1],[0,1/u]]); E=sp.diag(1,-1)
pr=lambda M: M.subs(u,1/u)
H=sp.Matrix([[d,1],[-1,d]])
print('unit T', sp.simplify(pr(Tm).T*H*Tm-H)==sp.zeros(2), ' unit S', sp.simplify(Sm.T*H*Sm-H)==sp.zeros(2))
# uniqueness of H among all 2x2 forms X with g'^T X g = X for S,T
x=sp.symbols('x0:4'); X=sp.Matrix(2,2,x)
eqs=list(pr(Tm).T*X*Tm-X)+list(Sm.T*X*Sm-X)
print('solutions forme:', sp.solve([sp.simplify(e*u**2) for e in eqs],x,dict=True))
# bar: rho(εgε) = E rho(g)' E on generators: εTε = T^{-1}, εSε = S^{-1}
print('bar T',sp.simplify(E*pr(Tm)*E-Tm.inv())==sp.zeros(2),' bar S',sp.simplify(E*Sm*E-Sm.inv())==sp.zeros(2))
eps=((1,0),(0,-1))
bar=lambda g: imul(imul(eps,g),eps)
print('εTε=T^-1 ?',bar(((1,1),(0,1))),' εSε=',bar(((0,-1),(1,0))))
# K+Q
Pm=Sm*Tm; J0=sp.Matrix([[0,1],[-1,0]])
K=Pm*E*H*J0.inv(); Q=Pm*E*pr(Pm)*E
print('K',sp.simplify(K).tolist(),' Q',sp.simplify(Q).tolist(),' K+Q=I',sp.simplify(K+Q)==sp.eye(2))
# report's explicit K entry check: K=[[δ/u,1/u],[1/u,-u^2]]
print('K annonce?',sp.simplify(K-sp.Matrix([[d/u,1/u],[1/u,-u**2]]))==sp.zeros(2))
# J0 H^T E w = (N6/δ) e1 ?
w=sp.Matrix([1,-d])
print('J0 H^T E w =',sp.simplify(J0*H.T*E*w).T, ' ; H^-T... (G\')^{-1}=H^{-T}G^T H^T test plus bas')
# step 3 claim: rho(γ) w = G K G^{-1} e1. Compute generically
# numeric checks with random g in SL2(Z)
def rg():
    M=((1,0),(0,1))
    for _ in range(random.randint(1,12)):
        k=random.randint(-4,4); M=imul(M,((1,k),(0,1))); M=imul(M,((0,-1),(1,0)))
    return M
def iinv(g): (a,b),(c,dd)=g; return ((dd,-b),(-c,a))
Uz=((0,-1),(1,1))
assert imul(((0,-1),(1,0)),((1,1),(0,1)))==Uz
cnt={'A_formula':0,'B':0,'C':0,'main':0,'bonus':0,'gg':0}
N=300
for _ in range(N):
    g=rg(); (p,q),(r,t)=g
    gam_=imul(imul(g,Uz),iinv(bar(g)))
    if gam_==((q*t+q*r-p*r,q*q+q*p-p*p),(t*t+t*r-r*r,t*q+t*p-r*p)): cnt['A_formula']+=1
    uu=random.randrange(2,P); R=Rep(uu); R2=Rep(inv(uu))
    G=R.rho(g); Gp=R2.rho(g)
    Em=[[1,0],[0,P-1]]
    if R.rho(bar(g))==mmul(mmul(Em,Gp),Em): cnt['B']+=1
    dd=(uu-inv(uu))%P; Hn=[[dd,1],[P-1,dd]]
    GpT=[[Gp[0][0],Gp[1][0]],[Gp[0][1],Gp[1][1]]]
    if mmul(mmul(GpT,Hn),G)==Hn: cnt['C']+=1
    Mg=R.rho(gam_); Mgg=R.rho(imul(gam_,bar(gam_)))
    lhs=[(Mg[i][0]-dd*Mg[i][1])%P for i in range(2)]
    rhs=[((1 if i==0 else 0)-Mgg[i][0])%P for i in range(2)]
    if lhs==rhs: cnt['main']+=1
    # bonus: J(γ)=Σ(γU^{-1})-Σ(γŪ) for arbitrary γ (use random g as γ)
    Jg=(G[1][0]-dd*G[1][1])%P
    if Jg==(R.rho(imul(g,iinv(Uz)))[1][0]-R.rho(imul(g,bar(Uz)))[1][0])%P: cnt['bonus']+=1
print(cnt,'sur',N)
# γγ̄ = -γ_{a-1} T^{-1} on golden normalized
ok=0;n=0
for s in range(2,3000):
    for a in range(1,s):
        if (a*a+a-1)%s: continue
        g=gam(a,s); assert g[1][1]==a+1
        n+=1; lhs=imul(g,bar(g)); g1=gam(a-1,s); rhs=imul(g1,((1,-1),(0,1))); rhs=tuple(tuple(-x for x in r) for r in rhs)
        ok+= lhs==rhs
print('γγ̄=-γ_{a-1}T^-1 :',ok,'/',n)
