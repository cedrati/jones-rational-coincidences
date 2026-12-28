# Bibliotheque independante : polynomes de Laurent exacts en u (dict exposant->coeff),
# modele 1 : rho(S)=[[0,-1],[1,0]], rho(T)=[[u,1],[0,1/u]].
import sys
sys.path.insert(0,'/home/claude/note42_seuil')
from math import gcd

def L(d): return {k:v for k,v in d.items() if v}
def add(p,r,c=1):
    o=dict(p)
    for k,v in r.items(): o[k]=o.get(k,0)+c*v
    return L(o)
def mul(p,r):
    o={}
    for i,x in p.items():
        for j,y in r.items(): o[i+j]=o.get(i+j,0)+x*y
    return L(o)
def sc(p,c,k=0): return L({e+k:c*v for e,v in p.items()})
def prime(p): return {-e:v for e,v in p.items()}
ONE={0:1}; U={1:1}; UI={-1:1}; DEL={1:1,-1:-1}; N6={2:1,0:-1,-2:1}
def mm(X,Y): return [[add(mul(X[i][0],Y[0][j]),mul(X[i][1],Y[1][j])) for j in range(2)] for i in range(2)]
def qn(k):
    if k>=0: return {k-1-2*j:1 for j in range(k)}
    return sc(qn(-k),-1)
def RT(k): return [[{k:1},qn(k)],[{},{-k:1}]]
RSm=[[{},{0:-1}],[{0:1},{}]]
ID=[[{0:1},{}],[{},{0:1}]]
NEG=[[{0:-1},{}],[{},{0:-1}]]
def imul(A,B):
    return ((A[0][0]*B[0][0]+A[0][1]*B[1][0],A[0][0]*B[0][1]+A[0][1]*B[1][1]),
            (A[1][0]*B[0][0]+A[1][1]*B[1][0],A[1][0]*B[0][1]+A[1][1]*B[1][1]))
def decomp(g):
    """g in SL2(Z) -> liste de lettres ('T',k),('S',),('-',) avec g = produit (gauche->droite)."""
    (a,b),(c,d)=g; w=[]
    while c!=0:
        k=a//c
        w.append(('T',k)); a,b=a-k*c,b-k*d          # g = T^k g1
        w.append(('S',)); a,b,c,d=c,d,-a,-b          # g1 = S g2
    if a==-1: w.append(('-',)); a,b,d=1,-b,1
    w.append(('T',b))
    return w
def rho(g):
    M=ID
    for x in decomp(g):
        if x[0]=='T': M=mm(M,RT(x[1]))
        elif x[0]=='S': M=mm(M,RSm)
        else: M=mm(M,NEG)
    return M
def wordmat(w):
    M=((1,0),(0,1))
    for x in w:
        if x[0]=='T': M=imul(M,((1,x[1]),(0,1)))
        elif x[0]=='S': M=imul(M,((0,-1),(1,0)))
        else: M=imul(M,((-1,0),(0,-1)))
    return M
def gam(a,s):
    a%=s; ai=pow(a,-1,s); return ((a,(a*ai-1)//s),(s,ai))
def Sig(a,s): return rho(gam(a,s))[1][0]
def Jon(a,s):
    M=rho(gam(a,s)); return add(M[1][0],mul(DEL,M[1][1]),-1)
def norm(p):
    if not p: return ()
    m=min(p); M=max(p); sg=1 if p[m]>0 else -1
    return tuple(sg*p.get(m+i,0) for i in range(M-m+1))
def unit(p,r):
    """renvoie (eps,k) si p = eps u^k r, sinon None"""
    if not p or not r or len(p)!=len(r): return None
    k=min(p)-min(r); eps=p[min(p)]//r[min(r)] if p[min(p)]%r[min(r)]==0 else 0
    if eps not in (1,-1): return None
    return (eps,k) if sc(r,eps,k)==p else None
def ev(p,x): return sum(v*x**e for e,v in p.items())
def golden_roots(s): return [a for a in range(1,s) if (a*a+a-1)%s==0]
