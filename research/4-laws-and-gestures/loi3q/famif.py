# 'if' direction for s=L*q: pick one-slot families (from fam1_all.txt), re-verify EXACTLY at two consecutive t,
# and list which primes q in each class are covered; remaining small primes checked against eq12000.txt
import sys, ast
from sympy import isprime, primerange
from fractions import Fraction
from lib import Spoly
from math import gcd
def cont(cf):
    K0,K1=1,cf[0]
    for c in cf[1:]: K0,K1=K1,c*K1+K0
    return K1
def bump(cf,i,t): c=list(cf); c[i]+=t; return c
def fr(cf):
    x=Fraction(0)
    for a in reversed(cf): x=1/(a+x)
    return x
L=int(sys.argv[1]); classes=[int(c) for c in sys.argv[2].split(',')]; QMAX=12000//L
coinc=set()
for line in open('research/2-composite-denominators/eq12000.txt'):
    s=int(line.split()[0])
    if s%L==0: coinc.add(s//L)
best={}
for line in open('research/2-composite-denominators/briques/fam1_all.txt'):
    parts=line.split(maxsplit=4); s=int(parts[0])
    if s%L or len(parts)<5: continue
    u,i,v,j=ast.literal_eval(parts[4])
    D=cont(bump(u,i,1))-cont(u)
    if D%L or D%(L*L): continue
    t0=min(u[i],v[j])-1; bu,bv=bump(u,i,-t0),bump(v,j,-t0)
    q0=cont(bu)//L; step=D//L
    if gcd(q0,step)!=1 or step not in (L,2*L): continue
    k=(step, q0%step)
    if k not in best or q0<best[k][0]: best[k]=(q0,bu,i,bv,j)
cov={}
for (step,r),(q0,bu,i,bv,j) in sorted(best.items()):
    # exact verification at slot offsets 0 and 1
    ok=True
    for t in (0,1):
        x,y=fr(bump(bu,i,t)),fr(bump(bv,j,t))
        assert x.denominator==y.denominator==L*(q0+step*t)
        ok&= Spoly(x.numerator,x.denominator)==Spoly(y.numerator,y.denominator)
    x,y=fr(bu),fr(bv); s=x.denominator; a,b=x.numerator,y.numerator
    nontriv=(a-b)%s!=0 and (a*b+1)%s!=0
    print(f"family step={step} q≡{r} (mod {step}) [q mod L={r%L}] q0={q0}: {bu} slot{i} ~ {bv} slot{j}  exact={ok} nontrivial={nontriv}")
    if ok and nontriv: cov[(step,r)]=q0
for c in classes:
    ps=[p for p in primerange(3,QMAX) if p%L==c%L and p!=L]
    unc=[p for p in ps if not any(p%st==r and p>=q0 for (st,r),q0 in cov.items())]
    print(f"class q≡{c} mod {L}: primes<{QMAX}: {len(ps)}, not covered by families: {unc}; of these with coincidence in data: {[p for p in unc if p in coinc]}")
