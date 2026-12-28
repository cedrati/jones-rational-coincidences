import sys; sys.path.insert(0,'/home/claude/note50_doree')
from lib import *
def inv(g): (a,b),(c,d)=g; return ((d,-b),(-c,a))
def bar(g): (a,b),(c,d)=g; return ((a,-b),(-c,d))
def tr(g): (a,b),(c,d)=g; return ((a,c),(b,d))
def neg(g): return tuple(tuple(-x for x in r) for r in g)
def Tm(k): return ((1,k),(0,1))
def Lm(k): return ((1,0),(k,1))
S_=((0,-1),(1,0)); U_=imul(S_,Tm(1))
def M(*gs):
    r=((1,0),(0,1))
    for g in gs: r=imul(r,g)
    return r
def F3(p,k):
    m,n=k+1,k+p+1; s=p*p*m*n-1; a=n*(p*m-1); return s,a%s,(a+p)%s
def F1(n): s=n**3+2*n*n+n+1; return s,n*n+n+1,n*n
def F2(n): s=n**3-2*n*n+n-1; return s,n*n-2*n,n*n-n-1
def GD(s,a): return s,a,a-1
