# exact values at u=zeta_{2n} (n=2..5) in Z[u]/Phi_{2n}(u), classes modulo mu_{2n} (= +-u^k)
import sys
from ql import *
from math import gcd
from collections import defaultdict
PHI={2:[1,0,1],3:[1,-1,1],4:[1,0,0,0,1],5:[1,-1,1,-1,1]}  # Phi_4,Phi_6,Phi_8,Phi_10 low->high
def red(p,n):
    m=2*n; ph=PHI[n]; d=len(ph)-1
    v=[0]*m
    for e,c in p.items(): v[e%m]+=c
    # reduce degree < d using monic ph
    for k in range(m-1,d-1,-1):
        c=v[k]
        if c:
            v[k]=0
            for j in range(d): v[k-d+j]-=c*ph[j]
    return tuple(v[:d])
def mulu(v,n):  # multiply by u
    ph=PHI[n]; d=len(ph)-1; w=[0]+list(v); c=w[d]; w=w[:d]
    for j in range(d): w[j]-=c*ph[j]
    return tuple(w)
def cls(v,n):
    best=None; w=v
    for k in range(2*n):
        for sg in (1,-1):
            x=tuple(sg*t for t in w)
            if best is None or x<best: best=x
        w=mulu(w,n)
    return best
def absq(v,n):  # |v|^2 class: v * conj(v) reduced
    p={i:c for i,c in enumerate(v) if c}; q={-i:c for i,c in enumerate(v) if c}
    return red(lmul(p,q),n)
if __name__=='__main__':
    SM=int(sys.argv[1])
    # exact |.|^2 tables by s mod n
    tab=defaultdict(set)
    data={}
    for s in range(2,SM):
        for a in range(1,s):
            if gcd(a,s)!=1: continue
            _,_,C,D,J=entries(a,s)
            r={}
            for n in (2,3,4,5):
                vJ,vS=red(J,n),red(C,n)
                tab[(n,s%n,'J')].add(absq(vJ,n)); tab[(n,s%n,'S')].add(absq(vS,n))
                r[n]=(cls(vJ,n),cls(vS,n))
            data[(s,a)]=(J,C,r)
    for k in sorted(tab): print(k,sorted(tab[k]))
    import pickle; pickle.dump(data,open('rootdata_%d.pkl'%SM,'wb'))
