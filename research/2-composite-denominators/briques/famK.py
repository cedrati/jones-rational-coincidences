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
    out=[cf]
    if cf[-1]>1: out.append(cf[:-1]+[cf[-1]-1,1])
    elif len(cf)>1: out.append(cf[:-2]+[cf[-2]+1])
    return out
def S_cf(cf):
    x=cf2frac(cf); return Spoly(x.numerator,x.denominator)
def dirs(r,K):
    for k in range(1,K+1):
        for pos in itertools.combinations(range(r),k):
            d=[0]*r
            for p in pos: d[p]=1
            yield tuple(d)
pairs=[tuple(map(int,l.split())) for l in open(sys.argv[1])]
N=int(sys.argv[2]); maxlen=int(sys.argv[3]); K=int(sys.argv[4])
found=0; t0=time.time(); out=open(sys.argv[5],'w')
for s,a,b in pairs[:N]:
    ok=None
    U=[f for x in (a,(-inv(a,s))%s) for f in forms(rcf(x,s)) if len(f)<=maxlen]
    V=[f for x in (b,(-inv(b,s))%s) for f in forms(rcf(x,s)) if len(f)<=maxlen]
    Su={tuple(u):S_cf(u) for u in U}; Sv={tuple(v):S_cf(v) for v in V}
    for u in U:
      if ok: break
      for v in V:
        if ok: break
        if Su[tuple(u)]!=Sv[tuple(v)]: continue
        cand_v={}
        for dv in dirs(len(v),K):
            cand_v.setdefault(tuple(cont([x+t*d for x,d in zip(v,dv)]) for t in range(1,K+3)),[]).append(dv)
        for du in dirs(len(u),K):
            key=tuple(cont([x+t*d for x,d in zip(u,du)]) for t in range(1,K+3))
            for dv in cand_v.get(key,[]):
                deg=max(sum(du),sum(dv))
                if all(S_cf([x+t*d for x,d in zip(u,du)])==S_cf([x+t*d for x,d in zip(v,dv)]) for t in range(1,deg+1)):
                    ok=(u,du,v,dv);break
            if ok: break
    found+=bool(ok)
    out.write(f"{s} {a} {b} {ok}\n")
print("pairs",min(N,len(pairs)),"family found",found,"time",time.time()-t0)
