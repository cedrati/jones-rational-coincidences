# single-slot (and paired-slot) affine families, rigorous check (two consecutive values suffice for 1 slot per side)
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
cache={}
def S_cf(cf):
    k=tuple(cf)
    if k not in cache:
        x=cf2frac(cf); cache[k]=Spoly(x.numerator,x.denominator)
    return cache[k]
def bump(cf,i,t): c=list(cf); c[i]+=t; return c
cls=[list(map(int,l.split())) for l in open(sys.argv[1])]
N=int(sys.argv[2])
t0=time.time(); out=open(sys.argv[3],'w')
npairs=0; nfam=0
for c in cls[:N]:
    s=c[0]
    for ii in range(1,len(c)):
      for jj in range(ii+1,len(c)):
        a,b=c[ii],c[jj]; npairs+=1
        U=[f for x in (a,(-inv(a,s))%s) for f in forms(rcf(x,s))]
        V=[f for x in (b,(-inv(b,s))%s) for f in forms(rcf(x,s))]
        hits=[]
        for u in U:
          for v in V:
            for i in range(len(u)):
              for j in range(len(v)):
                if cont(bump(u,i,1))!=cont(bump(v,j,1)): continue
                # S(u)=S(v) known (class); check t=1 (two consecutive values t=0,1)
                if S_cf(bump(u,i,1))==S_cf(bump(v,j,1)):
                    hits.append((u,i,v,j))
        if hits: nfam+=1
        out.write(f"{s} {a} {b} {len(hits)} {hits[0] if hits else ''}\n")
print("pairs",npairs,"with single-slot family",nfam, "time",time.time()-t0)
