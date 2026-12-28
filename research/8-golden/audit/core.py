# Audit indépendant : représentation quantique modèle 1, rho(S)=[[0,-1],[1,0]], rho(T)=[[u,1],[0,1/u]]
# (1) évaluation modulo P en un point u ; (2) Laurent exact (offset, liste d'entiers).
import random
P=(1<<61)-1
def inv(x): return pow(x,P-2,P)
def mmul(X,Y,p=P):
    return [[(X[0][0]*Y[0][0]+X[0][1]*Y[1][0])%p,(X[0][0]*Y[0][1]+X[0][1]*Y[1][1])%p],
            [(X[1][0]*Y[0][0]+X[1][1]*Y[1][0])%p,(X[1][0]*Y[0][1]+X[1][1]*Y[1][1])%p]]
def imul(X,Y):
    return ((X[0][0]*Y[0][0]+X[0][1]*Y[1][0],X[0][0]*Y[0][1]+X[0][1]*Y[1][1]),
            (X[1][0]*Y[0][0]+X[1][1]*Y[1][0],X[1][0]*Y[0][1]+X[1][1]*Y[1][1]))
def word(g):
    """mot en ('T',k),('S',),('-',) dont le produit gauche->droite vaut g (Euclide, indep.)"""
    (a,b),(c,d)=g; assert a*d-b*c==1
    w=[]
    while c!=0:
        # g = T^k S g' avec g' = S^{-1} T^{-k} g
        k=a//c if c>0 else -((-a)//(-c)) if False else a//c
        a,b=a-k*c,b-k*d
        w.append(('T',k)); w.append(('S',))
        a,b,c,d=c,d,-a,-b
    if a==-1: w.append(('-',)); a,b,d=1,-b,1
    assert a==1 and d==1
    w.append(('T',b)); return w
def evalword(w):
    M=((1,0),(0,1))
    for x in w:
        if x[0]=='T': M=imul(M,((1,x[1]),(0,1)))
        elif x[0]=='S': M=imul(M,((0,-1),(1,0)))
        else: M=imul(M,((-1,0),(0,-1)))
    return M
class Rep:
    def __init__(s,u): s.u=u%P; s.ui=inv(u)
    def T(s,k):
        u=s.u if k>=0 else s.ui; n=abs(k)
        uk=pow(u,n,P); uki=inv(uk)
        # [k]_u = (u^k-u^-k)/(u-1/u)
        q=(pow(s.u,k%(P-1),P)-pow(s.ui,k%(P-1),P))*inv((s.u-s.ui)%P)%P
        return [[pow(s.u,k%(P-1),P),q],[0,pow(s.ui,k%(P-1),P)]]
    def rho(s,g):
        M=[[1,0],[0,1]]
        for x in word(g):
            if x[0]=='T': M=mmul(M,s.T(x[1]))
            elif x[0]=='S': M=mmul(M,[[0,P-1],[1,0]])
            else: M=[[(-v)%P for v in r] for r in M]
        return M
def gam(a,s):
    a%=s; ai=pow(a,-1,s); return ((a,(a*ai-1)//s),(s,ai))
# ---------- Laurent exact : (off, [coeffs]) ----------
def Lnorm(p):
    o,c=p
    i=0
    while i<len(c) and c[i]==0: i+=1
    j=len(c)
    while j>i and c[j-1]==0: j-=1
    return (o+i,c[i:j]) if i<j else (0,[])
def Ladd(p,q,cq=1):
    if not q[1]: return p
    if not p[1]: return (q[0],[cq*x for x in q[1]])
    o=min(p[0],q[0]); n=max(p[0]+len(p[1]),q[0]+len(q[1]))-o
    r=[0]*n
    for i,x in enumerate(p[1]): r[p[0]-o+i]+=x
    for i,x in enumerate(q[1]): r[q[0]-o+i]+=cq*x
    return Lnorm((o,r))
def Lmul(p,q):
    if not p[1] or not q[1]: return (0,[])
    r=[0]*(len(p[1])+len(q[1])-1)
    for i,x in enumerate(p[1]):
        if x:
            for j,y in enumerate(q[1]): r[i+j]+=x*y
    return Lnorm((p[0]+q[0],r))
def Lmon(k,c=1): return (k,[c])
Z=(0,[]); ONE=(0,[1])
def Lmm(X,Y):
    return [[Ladd(Lmul(X[i][0],Y[0][j]),Lmul(X[i][1],Y[1][j])) for j in range(2)] for i in range(2)]
def qint(k):
    if k==0: return Z
    if k>0: return Lnorm((-(k-1),[1 if i%2==0 else 0 for i in range(2*k-1)]))
    o,c=qint(-k); return (o,[-x for x in c])
def LT(k): return [[Lmon(k),qint(k)],[Z,Lmon(-k)]]
LS=[[Z,Lmon(0,-1)],[ONE,Z]]
def Lrho(g):
    M=[[ONE,Z],[Z,ONE]]
    for x in word(g):
        if x[0]=='T':
            # multiplication droite par T^k : (A,B;C,D)->(A u^k, A[k]+B u^-k ; ...)
            k=x[1]; q=qint(k)
            M=[[Lmul(r[0],Lmon(k)),Ladd(Lmul(r[0],q),Lmul(r[1],Lmon(-k)))] for r in M]
        elif x[0]=='S': M=[[r[1],(r[0][0],[-v for v in r[0][1]])] for r in M]
        else: M=[[(e[0],[-v for v in e[1]]) for e in r] for r in M]
    return M
DEL=(-1,[-1,0,1])
def Lshift(p,k,c=1): return (p[0]+k,[c*x for x in p[1]]) if p[1] else Z
def Lprime(p):
    o,c=p; return Lnorm((-(o+len(c)-1),c[::-1]))
