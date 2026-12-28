# search 1-parameter affine families through each class pair
import sys, itertools
from lib import *
from fractions import Fraction
def cf2frac(cf):
    x=Fraction(0)
    for a in reversed(cf): x=1/(a+x)
    return x
def cont(cf):  # denominator of [0;cf]
    p0,p1=1,0  # continuant K(cf)
    a,b=1,0
    # K(a1..an)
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
cls=[list(map(int,l.split())) for l in open('../eq12000.txt')]
N=int(sys.argv[1]); maxlen=int(sys.argv[2])
found=0; tried=0; fams={}
res=[]
for c in cls[:N]:
    s=c[0]; a,b=c[1],c[2]
    ok=None
    U=[f for x in (a,(-inv(a,s))%s) for f in forms(rcf(x,s))]
    V=[f for x in (b,(-inv(b,s))%s) for f in forms(rcf(x,s))]
    for u in U:
      if ok: break
      if len(u)>maxlen: continue
      for v in V:
        if ok: break
        if len(v)>maxlen: continue
        for du in itertools.product((0,1),repeat=len(u)):
          if ok: break
          if not any(du): continue
          for dv in itertools.product((0,1),repeat=len(v)):
            if not any(dv): continue
            good=True
            for t in range(1,max(len(u),len(v))+2):
                if cont([x+t*d for x,d in zip(u,du)])!=cont([x+t*d for x,d in zip(v,dv)]): good=False;break
            if not good: continue
            if all(S_cf([x+t*d for x,d in zip(u,du)])==S_cf([x+t*d for x,d in zip(v,dv)]) for t in (1,2,3)):
                ok=(u,du,v,dv);break
    tried+=1
    if ok: found+=1
    res.append((s,a,b,ok))
    print(s,a,b,ok,flush=True)
print("tried",tried,"in a family",found)
