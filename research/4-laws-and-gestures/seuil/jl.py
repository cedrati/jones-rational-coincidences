"""Exact Jones J_{p/q}(u) from the representation of note A (integer Laurent polys as dicts)."""
from fractions import Fraction
from math import gcd
def add(p,q):
    r=dict(p)
    for i,c in q.items():
        r[i]=r.get(i,0)+c
        if not r[i]:del r[i]
    return r
def mul(p,q):
    r={}
    for i,a in p.items():
        for j,b in q.items():r[i+j]=r.get(i+j,0)+a*b
    return {i:c for i,c in r.items() if c}
neg=lambda p:{i:-c for i,c in p.items()}
sh=lambda p,n:{i+n:c for i,c in p.items()}
DL={1:1,-1:-1};D2=mul(DL,DL);K=neg(add(D2,{0:1}))
def rho(m):
    a,b,c,d=m;assert a*d-b*c==1
    ops=[]
    while c:
        q=a//c;ops.append(q);a,b=a-q*c,b-q*d
        a,b,c,d=c,d,-a,-b
    assert a*d==1;last=b*d
    M=[{0:1},{},{},{0:1}]
    for q in ops:
        M=[sh(M[0],q),sh(M[1],-q),sh(M[2],q),sh(M[3],-q)]
        M=[add(M[0],mul(M[1],K)),add(M[0],neg(M[1])),add(M[2],mul(M[3],K)),add(M[2],neg(M[3]))]
    M=[sh(M[0],last),sh(M[1],-last),sh(M[2],last),sh(M[3],-last)]
    if a==-1: M=[neg(x) for x in M]
    return M,len(ops)
def divd(P,n):
    """divide Laurent poly P by delta^n = (u-1/u)^n exactly"""
    for _ in range(n):
        # P = (u - u^-1) Q ; from top: Q_{k-1} = P_k + Q_{k+1}
        if not P: return P
        top=max(P);bot=min(P);Q={}
        for k in range(top,bot,-1):
            v=P.get(k,0)+Q.get(k+1,0)
            if v:Q[k-1]=v
        # check
        assert mul(Q,DL)==P,"not divisible"
        P=Q
    return P
def mat(p,q):
    qi=pow(q,-1,p); d=(-qi)%p
    b=(-q*d-1)//p; assert -q*d-b*p==1
    return (-q,b,p,d)
def jones(p,q):
    M,n=rho(mat(p,q))
    J=divd(neg(M[3]),n-1)   # -delta * a', with M = delta^n rho
    s=sum(J.values())
    if s<0: J=neg(J); s=-s
    assert s==p,(p,q,s)
    return J
def norm(J):
    m=min(J);return tuple(J.get(m+i,0) for i in range(max(J)-m+1))
def slope(J):
    """W = 2*sum k c_k - (min+max)*J(1): invariant under +-u^k (for J(1)>0)"""
    m,M=min(J),max(J);return 2*sum(k*c for k,c in J.items())-(m+M)*sum(J.values()), M-m
def ded(q,p):
    s=Fraction(0)
    for i in range(1,p):
        x=Fraction(i,p);y=Fraction(i*q%p,p)
        s+=(x-Fraction(1,2))*(y-Fraction(1,2)) if y else 0
    return s
def murasugi_sig(p,q):
    # for p odd; uses q odd representative
    if q%2==0: q=q+p if q+p< 2*p else q-p
    return sum((-1)**((i*q)//p) for i in range(1,p))
def cf(p,q):
    """regular continued fraction of p/q"""
    r=[]
    while q:r.append(p//q);p,q=q,p%q
    return r
if __name__=="__main__":
    J=jones(5,2);print(J,slope(J))
    J=jones(7,3);print(J,slope(J))
