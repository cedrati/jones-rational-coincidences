"""Exact (unit-tracked) check of digit families via the slot formula:
g(A) = S * prod [[a_i,1],[1,0]] (n even); J(g) = -delta a'(rho(g)) exactly. If J_F(m)=eps u^j J_G(m) with the same
(eps,j) for two consecutive m, then for all m (slot formula: J = (alpha u^m + beta u^-m)/(delta N))."""
from jl import rho, divd, neg, mul, DL
def mm(x,y):return (x[0]*y[0]+x[1]*y[2],x[0]*y[1]+x[1]*y[3],x[2]*y[0]+x[3]*y[2],x[2]*y[1]+x[3]*y[3])
def g_of(A):
    A=list(A)
    if len(A)%2: A=A[:-1]+[A[-1]-1,1]
    M=(1,0,0,1)
    for a in A: M=mm(M,(a,1,1,0))
    g=mm((0,-1,1,0),M); assert g[0]*g[3]-g[1]*g[2]==1
    return g
def Jg(g):
    M,n=rho(g); P=neg(M[3])
    return divd(P,n-1) if n>=1 else mul(P,DL)
def unit(P,Q):
    """return (eps,j) with P = eps u^j Q, or None"""
    if not P or not Q: return None
    j=min(P)-min(Q); eps=P[min(P)]//Q[min(Q)] if P[min(P)]%Q[min(Q)]==0 else None
    if eps not in (1,-1): return None
    return (eps,j) if all(P.get(k+j,0)==eps*c for k,c in Q.items()) and len(P)==len(Q) else None
def family(F,G,ms):
    out=[]
    for m in ms:
        out.append(unit(Jg(g_of(F(m))),Jg(g_of(G(m)))))
    return out
if __name__=="__main__":
    F1=lambda m:[2,1,3,2,m,1,1,2]; G1=lambda m:[2,2,m,1,1,1,3,2]
    F2=lambda m:[2,1,3,1,1,m,2,2]; G2=lambda m:[2,1,1,m,2,1,3,2]
    for F,G in ((F1,G1),(F2,G2)):
        r=family(F,G,range(1,31)); print(r[:4], 'all same unit:',len(set(r))==1 and None not in r)
        from fam import val
        print([val(F(m))[0] for m in range(1,6)],[val(G(m))[0] for m in range(1,6)])
