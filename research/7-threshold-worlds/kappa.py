"""al() and key() copied verbatim from note44 research/1-threshold-23/kap.py and spec.py (Jones rep mod 2^61-1)."""
from math import gcd
from collections import defaultdict,Counter
import re,pickle
P=(1<<61)-1;U=1234567890123457;UI=pow(U,-1,P);DE=(U-UI)%P
def al(l):  # l: matrix (a,b,c,d) -> al of rep, rep with S=(0,-1;1,0), T=(u,1;0,1/u); word by Euclid
    a,b,c,d=l;w=[]
    while c:k=a//c;w.append(k);a,b=a-k*c,b-k*d;a,b,c,d=c,d,-a,-b
    s=a;last=a*b;x=(1,0,0,1)
    def T(x,k):
        p=pow(U,k%(P-1),P);q=pow(UI,k%(P-1),P);m=(p-q)*DI%P
        return (x[0]*p%P,(x[0]*m+x[1]*q)%P,x[2]*p%P,(x[2]*m+x[3]*q)%P)
    for k in w:
        x=T(x,k);x=(x[1],-x[0]%P,x[3],-x[2]%P)
    x=T(x,last)
    return s*(DE*DE*x[1]+DE*(x[3]-x[0])-x[2])%P, s*(x[0]+x[2]*DI)%P,s*(x[3]-x[2]*DI)%P
DI=pow(DE,-1,P)

def key(G,H):
    p=G[2];n,b=H[0]-G[0],p;g=gcd(n,b);n//=g;b//=g
    if b==1:return None
    A,B=al(G),al(H)
    if A[1:]!=B[1:] or A[0]==0:return None
    k=B[0]*pow(A[0],-1,P)%P;j=n//b;k=k*pow(UI,(2*j)%(P-1),P)%P;n%=b
    n2=(-n)%b;k2=pow(k,-1,P)*pow(U,2,P)%P
    if n2<n:n,k=n2,k2
    return b,n,k
