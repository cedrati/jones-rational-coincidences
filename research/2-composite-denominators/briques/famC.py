import sys, itertools, time
sys.argv_save=sys.argv; 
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
pairs=[tuple(map(int,l.split())) for l in open(sys.argv[1])]
N=int(sys.argv[2]); maxlen=int(sys.argv[3]); COEF=eval(sys.argv[5])
found=0; t0=time.time(); out=open(sys.argv[4],'w')
for s,a,b in pairs[:N]:
    ok=None
    U=[f for x in (a,(-inv(a,s))%s) for f in forms(rcf(x,s)) if len(f)<=maxlen]
    V=[f for x in (b,(-inv(b,s))%s) for f in forms(rcf(x,s)) if len(f)<=maxlen]
    Su={tuple(u):S_cf(u) for u in U}; Sv={tuple(v):S_cf(v) for v in V}
    for u in U:
      if ok: break
      for v in V:
        if ok: break
        if Su[tuple(u)]!=Sv[tuple(v)]: continue   # raw equality required at t=0
        cand_v={}
        for dv in itertools.product(COEF,repeat=len(v)):
            if any(dv):
                cand_v.setdefault(tuple(cont([x+t*d for x,d in zip(v,dv)]) for t in range(1,9)),[]).append(dv)
        for du in itertools.product(COEF,repeat=len(u)):
            if not any(du): continue
            key=tuple(cont([x+t*d for x,d in zip(u,du)]) for t in range(1,9))
            for dv in cand_v.get(key,[]):
                deg=max(sum(x!=0 for x in du),sum(x!=0 for x in dv))
                if all(S_cf([x+t*d for x,d in zip(u,du)])==S_cf([x+t*d for x,d in zip(v,dv)]) for t in range(1,deg+1)):
                    ok=(u,du,v,dv);break
            if ok: break
    found+=bool(ok)
    out.write(f"{s} {a} {b} {ok}\n")
print("pairs",min(N,len(pairs)),"multi-slot family found",found,"time",time.time()-t0)
