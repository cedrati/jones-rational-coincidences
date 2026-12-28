import sys
exec(open('/home/claude/note42_seuil/conj12.py').read().split("# the published")[0])
from fractions import Fraction as F
from math import gcd
def val(c):
    x=F(0)
    for d in reversed(c): x=1/(d+x)
    return x
def S(x): x=x%1; return tuple(RS(x.numerator+x.denominator,x.denominator)[1])
def cfs(a,b):
    r=[]
    while b: r.append(a//b); a,b=b,a%b
    r=r[1:]
    out=[r]
    if r[-1]>1: out.append(r[:-1]+[r[-1]-1,1])
    return out
L=int(sys.argv[1]); dens=sorted(set([L*k for k in range(1,int(sys.argv[2])+1)]+[L*L]))
blocks=[c for d in dens for k in range(1,d) if gcd(k,d)==1 for c in cfs(k,d)]
res={}
def comp(c):
    x=1-val(c); return cfs(x.numerator,x.denominator)[0]
MODE=sys.argv[3]
def FL(c,k):
    return [c, c[::-1], comp(c), comp(c)[::-1]][k]
cand=[(A,B,i,j) for A in blocks for B in blocks for i in range(4) for j in range(4) if not (i==0 and j==0) or MODE=='all']
for A,B,i,j in cand:
    if A==B: continue
    good=True; fam=[]
    for m in (1,2,3):
        x,y=val(A+[m]+B),val(FL(B,i)+[m]+FL(A,j))
        s=x.denominator
        if y.denominator!=s or S(x)!=S(y): good=False;break
        a,b=x.numerator,y.numerator
        if (a-b)%s==0 or (a*b+1)%s==0: good=False;break
        fam.append(s)
    if not good: continue
    if fam[0]%L: continue
    q0=fam[0]//L; dq=(fam[1]-fam[0])//L
    reach={(q0+j*dq)%(2*L) for j in range(2*L)}
    reach={r for r in reach if r%2==1 and r%L!=0} if L%2 else {r for r in reach if r%2==1}
    if reach: res.setdefault(tuple(sorted(reach)),(A,B,fam))
cls=set()
for k,(A,B,fam) in res.items(): cls|={r%L for r in k}
print(L,MODE,'families giving odd q prime to L:',len(res),' residues of q mod L reached:',sorted(cls))
for k,v in list(sorted(res.items()))[:6]: print('  ',k,v[0],v[1],[f//L for f in v[2]])
