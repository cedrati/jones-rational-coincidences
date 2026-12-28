import sys, random, time
sys.path.insert(0,'/home/claude/note52_audit_doree')
from core import *
import numpy as np
from math import gcd
random.seed(7)
def check_mod(s,a,pts):
    for u in pts:
        R=Rep(u); A=R.rho(gam(a,s)); B=R.rho(gam(a-1,s)); d=(u-inv(u))%P; ui=inv(u)
        if (A[1][0]-d*A[1][1]-ui*B[1][0])%P: return False
        if (A[0][0]-d*A[0][1]-1-ui*B[0][0])%P: return False
    return True
t0=time.time(); tested=0; ok=0; ss=[]
while len(ss)<300:
    s=random.randint(10**4,10**6)
    ar=np.arange(s,dtype=np.int64); r=np.nonzero((ar*ar+ar-1)%s==0)[0]
    if len(r): ss.append((s,[int(x) for x in r]))
for s,roots in ss:
    for a in roots:
        tested+=1; ok+=check_mod(s,a,[random.randrange(2,P) for _ in range(3)])
print('s aléatoires 1e4..1e6 ayant racine dorée:',len(ss),'s,',tested,'racines, OK',ok,'%.1fs'%(time.time()-t0))
# exact sample
t0=time.time(); ne=0; oke=0
for s,roots in ss[:40]:
    a=roots[0]
    A=Lrho(gam(a,s)); B=Lrho(gam(a-1,s))
    J=Ladd(A[1][0],Lmul(DEL,A[1][1]),-1); ne+=1; oke+= J==Lshift(B[1][0],-1)
print('exact échantillon',ne,'OK',oke,'%.1fs'%(time.time()-t0))
# very large s via norm form, mod check
big=0;bok=0
for _ in range(200):
    while True:
        p=random.randint(-10**6,10**6); q=random.randint(-10**6,10**6)
        if gcd(p,q)==1: break
    # t,r with p t - q r = 1
    def eg(x,y):
        if y==0: return (1,0,x)
        u_,v_,g_=eg(y,x%y); return (v_,u_-(x//y)*v_,g_)
    t_,mr,g_=eg(p,q)  # p*t_+q*mr = g_ = ±1
    t=t_*g_; r=-mr*g_
    assert p*t-q*r==1
    s=t*t+t*r-r*r; a=q*t+q*r-p*r
    if s<0: continue
    if s<2: continue
    a%=s; big+=1
    assert (a*a+a-1)%s==0
    bok+=check_mod(s,a,[random.randrange(2,P) for _ in range(2)])
print('s grands (forme normique, jusqu\'à ~1e12):',big,'OK',bok)
