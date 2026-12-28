import sys, random, time
sys.path.insert(0,'/home/claude/note52_audit_doree')
from core import *
from math import gcd
random.seed(52)
def Lev(p,u):  # eval Laurent mod P
    o,c=p; r=0; x=pow(u,o%(P-1),P)
    for v in c: r=(r+v*x)%P; x=x*u%P
    return r
# 0. relations of SL2(Z) in rho (exact, symbolic via Laurent)
S=LS; T=LT(1)
S2=Lmm(S,S); S4=Lmm(S2,S2); ST=Lmm(S,T); ST3=Lmm(Lmm(ST,ST),ST)
print('S^4=I',S4==[[ONE,Z],[Z,ONE]],' (ST)^3=S^2',ST3==S2)
# Lrho vs Rep at random point
for _ in range(50):
    s=random.randint(2,400); a=random.randint(1,s-1)
    if gcd(a,s)!=1: continue
    g=gam(a,s); M=Lrho(g); u=random.randrange(2,P); R=Rep(u)
    assert [[Lev(M[i][j],u) for j in range(2)] for i in range(2)]==R.rho(g)
    assert all(sum(M[1][0][1])==s for _ in [0])
print('Lrho == Rep, Sigma(1)=s ok')
def golden(s): return [a for a in range(1,s) if (a*a+a-1)%s==0]
# 1. exact: all golden s<3000
t0=time.time(); n=0; bad=[]
for s in range(2,3000):
    for a in golden(s):
        n+=1
        A=Lrho(gam(a,s)); B=Lrho(gam(a-1,s))
        J=Ladd(A[1][0],Lmul(DEL,A[1][1]),-1)
        top=Ladd(A[0][0],Lmul(DEL,A[0][1]),-1)
        ok1 = J==Lshift(B[1][0],-1)
        ok2 = top==Ladd(ONE,Lshift(B[0][0],-1))
        if not(ok1 and ok2): bad.append((s,a,ok1,ok2))
print('exact golden s<3000:',n,'cas, échecs',bad[:5],len(bad),'%.1fs'%(time.time()-t0))
# negative control: non-golden a: identity should fail
nf=0;nt=0
for s in range(3,400):
    for a in range(2,s):
        if gcd(a,s)!=1 or gcd(a-1,s)!=1 or (a*a+a-1)%s==0: continue
        A=Lrho(gam(a,s)); B=Lrho(gam(a-1,s))
        J=Ladd(A[1][0],Lmul(DEL,A[1][1]),-1); nt+=1
        if J==Lshift(B[1][0],-1): nf+=1
print('contrôle négatif s<400 non dorés:',nt,'testés, identité vraie dans',nf)
