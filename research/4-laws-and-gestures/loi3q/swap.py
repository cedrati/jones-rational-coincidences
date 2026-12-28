# block-swap families [A,m,B] ~ [F(B),m,G(A)], F,G in {same fraction (2 forms), complement (2 forms)}
# exact: two consecutive m equal => all m (single slot lemma). Report families with L | s(m) for all m.
import sys
from fractions import Fraction
from math import gcd
from collections import defaultdict
from lib import digits
L=int(sys.argv[1]); Dmax=int(sys.argv[2]); onlymult=int(sys.argv[3])
P=(1<<61)-1; Q0=[1234567891011, 987654321987]
def cfrac(x):  # regular cf of x in (0,1)
    out=[]; n,d=x.numerator,x.denominator
    while n:
        out.append(d//n); n,d=d%n,n
    return out
def forms(cf):
    o=[cf]
    if cf[-1]>1: o.append(cf[:-1]+[cf[-1]-1,1])
    elif len(cf)>1: o.append(cf[:-2]+[cf[-2]+1])
    return o
def K(cf):
    a,b=1,0
    for c in cf: a,b=c*a+b,a
    return a
def tofrac(cf):
    x=Fraction(0)
    for c in reversed(cf): x=1/(c+x)
    return x
def Sval(cf,q0):
    x=tofrac(cf); a,s=x.numerator,x.denominator
    # S from negative cf of a/s+1
    M=[[1,0],[0,1]]
    for c in digits(a,s):
        qc=(pow(q0,c,P)-1)*pow(q0-1,P-2,P)%P; t=pow(q0,c-1,P)
        A=[[qc,(-t)%P],[1,0]]
        M=[[(M[i][0]*A[0][j]+M[i][1]*A[1][j])%P for j in range(2)] for i in range(2)]
    return M[1][0]
blocks=[]
for d in range(2,Dmax+1):
    if onlymult and d%L: continue
    for n in range(1,d):
        if gcd(n,d)==1: blocks.append(Fraction(n,d))
print("blocks",len(blocks),file=sys.stderr)
def info(cf): return (K(cf),K(cf[:-1]),K(cf[1:]))   # den, den drop-last, den drop-first
F=defaultdict(list)  # x -> list of (cf, info) for "image" choices
fam=[]; seen=set()
for xa in blocks:
  for xb in blocks:
    dA,dB=xa.denominator,xb.denominator
    if (dA*dB)%L: continue
    for A in forms(cfrac(xa)):
      iA=info(A)
      for B in forms(cfrac(xb)):
        iB=info(B)
        c_u=iA[0]*iB[2]+iA[1]*iB[0]          # s(m)=m*dA*dB + c_u
        if c_u%L: continue
        for yb in (xb,1-xb):
          for Bp in forms(cfrac(yb)):
            iBp=info(Bp)
            for ya in (xa,1-xa):
              for Ap in forms(cfrac(ya)):
                iAp=info(Ap)
                if iBp[0]*iAp[2]+iBp[1]*iAp[0]!=c_u: continue
                u1=A+[1]+B; v1=Bp+[1]+Ap
                if u1==v1: continue
                ok=all(Sval(A+[m]+B,q0)==Sval(Bp+[m]+Ap,q0) for m in (1,2) for q0 in Q0)
                if not ok: continue
                # nontrivial at m=1?
                x=tofrac(u1); y=tofrac(v1); s=x.denominator; a,b=x.numerator,y.numerator
                triv=(a-b)%s==0 or (a*b+1)%s==0
                key=(tuple(A),tuple(B),tuple(Bp),tuple(Ap))
                if triv or key in seen: continue
                seen.add(key)
                step=dA*dB//L; c=c_u//L
                g=gcd(step,L*L); fam.append((dA,dB,step,(g,(c+step)%g),A,B,Bp,Ap,c+step))
res=defaultdict(list)
for f in fam: res[(f[3])].append(f)
for k in sorted(res,key=str):
    ex=sorted(res[k],key=lambda f:f[8])[:3]
    print("(modulus g=gcd(step,L^2), q mod g)",k,"#fam",len(res[k]),"examples (dA,dB,q at m=1,u,v):",[(f[0],f[1],f[8],f[4],f[5],'~',f[6],f[7]) for f in ex])
