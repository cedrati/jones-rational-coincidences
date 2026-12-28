# check r-formula for random gamma in SL2(Z) (C>0), d = psi2 gamma^{-1}
from rho import *
from sig2formula import f10
import random, sympy as sp
random.seed(7)
def mat(G,k): return sp.Matrix(2,2,lambda i,j: hder(G[i][j],k))
Ssp=sp.Matrix([[0,-1],[1,0]])
ok=0;bad=0
for trial in range(400):
    G=[[{0:1},{}],[{},{0:1}]]
    for _ in range(random.randint(1,14)):
        g=random.choice(['T','t','S'])
        G=mm(G,{'T':Tm,'t':Ti,'S':Sm}[g])
    r0,r1,r2=mat(G,0),mat(G,1),mat(G,2)
    A,B,C,D=r0[0,0],r0[0,1],r0[1,0],r0[1,1]
    if C==0: continue
    sgn=1
    if C<0: A,B,C,D=-A,-B,-C,-D; sgn=-1
    assert r1==r0*Ssp-Ssp*r0
    psi2=r2+2*(Ssp*r1-r1*Ssp)+(Ssp*Ssp*r0-2*Ssp*r0*Ssp+r0*Ssp*Ssp)
    d=psi2*r0.inv()
    if F(str(d[1,0]))==f10(int(A),int(C),int(D)): ok+=1
    else: bad+=1
print('r-formula ok',ok,'bad',bad)
# degree N vs regular CF of s/a
def regsum(s,a):
    t=0
    while a: t+=s//a; s,a=a,s%a
    return t
badN=0;n=0
for s in range(2,300):
    for a in range(1,s):
        if gcd(a,s)==1:
            n+=1
            if len(Spoly(a,s))-1!=regsum(s,a)-1: badN+=1
print('N = (sum of partial quotients of s/a) - 1 :',n,'fractions, failures',badN)
