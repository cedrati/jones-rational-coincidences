# affine families u+t*du ~ v+t*dv, coefficients in {0..C}, <=K nonzero per side; proof: S poly in Q=q^t of deg<=sum(d); check t=0..D
import sys, itertools, time
from lib import *
from fractions import Fraction
def cf2frac(cf):
    x=Fraction(0)
    for a in reversed(cf): x=1/(a+x)
    return x
def cont(cf):
    K0,K1=1,cf[0]
    for c in cf[1:]: K0,K1=K1,c*K1+K0
    return K1
def forms(cf):
    out=[list(cf)]
    if cf[-1]>1: out.append(list(cf[:-1])+[cf[-1]-1,1])
    elif len(cf)>1: out.append(list(cf[:-2])+[cf[-2]+1])
    return out
cache={}
def S_cf(cf):
    k=tuple(cf)
    if k not in cache:
        x=cf2frac(cf); cache[k]=Spoly(x.numerator,x.denominator)
    return cache[k]
def dirs(r,K,C):
    for k in range(1,K+1):
        for pos in itertools.combinations(range(r),k):
            for cs in itertools.product(range(1,C+1),repeat=k):
                if C>1 and max(cs)==1 and False: pass
                d=[0]*r
                for p,c in zip(pos,cs): d[p]=c
                yield tuple(d)
def search(s,a,b,K,C,T=(1,2,3)):
    U=[f for x in (a,(-inv(a,s))%s,(s-a)%s,inv(a,s)) for f in forms(rcf(x,s))]
    V=[f for x in (b,(-inv(b,s))%s,(s-b)%s,inv(b,s)) for f in forms(rcf(x,s))]
    for u in U:
      for v in V:
        if S_cf(u)!=S_cf(v): continue
        cand={}
        for dv in dirs(len(v),K,C):
            cand.setdefault(tuple(cont([x+t*d for x,d in zip(v,dv)]) for t in T),[]).append(dv)
        for du in dirs(len(u),K,C):
            key=tuple(cont([x+t*d for x,d in zip(u,du)]) for t in T)
            for dv in cand.get(key,[]):
                D=max(sum(du),sum(dv))
                if all(S_cf([x+t*d for x,d in zip(u,du)])==S_cf([x+t*d for x,d in zip(v,dv)]) for t in range(1,D+1)):
                    return (u,du,v,dv)
    return None
if __name__=="__main__":
    L=[tuple(map(int,l.split()[:3])) for l in open(sys.argv[1])]
    K,C=int(sys.argv[2]),int(sys.argv[3]); out=open(sys.argv[4],'w'); t0=time.time(); n=0
    for s,a,b in L:
        h=search(s,a,b,K,C); n+=bool(h)
        out.write(f"{s} {a} {b} {h}\n"); out.flush()
    print(len(L),n,time.time()-t0)
