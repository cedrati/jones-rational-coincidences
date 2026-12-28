# Generative test: does the pair arise as  [A,m,B] -> [F(B), m, G(A)] with F,G in {alt CF forms, complement forms}?
import sys
from lib import *
from fractions import Fraction
from collections import Counter
def cf2frac(cf):
    x=Fraction(0)
    for a in reversed(cf): x=1/(a+x)
    return x
def forms(cf):
    if not cf: return []
    out=[cf]
    if cf[-1]>1: out.append(cf[:-1]+[cf[-1]-1,1])
    elif len(cf)>1: out.append(cf[:-2]+[cf[-2]+1])
    return out
def comp(X):
    x=1-cf2frac(X)
    return rcf(x.numerator,x.denominator) if x>0 else []
def variants(X):
    out={}
    for f in forms(X): out[('id',tuple(f))]=f
    for f in forms(comp(X)): out[('c',tuple(f))]=f
    for f in forms(X[::-1]): out[('r',tuple(f))]=f
    for f in forms(comp(X)[::-1]): out[('cr',tuple(f))]=f
    return out
cls=[list(map(int,l.split())) for l in open(sys.argv[1])]
N=int(sys.argv[2])
st=Counter(); rulestat=Counter(); unexp=[]; unexpall=[]
for c in cls[:N]:
    s=c[0]
    for ii in range(1,len(c)):
      for jj in range(ii+1,len(c)):
        a,b=c[ii],c[jj]
        target={b%s,(-inv(b,s))%s}
        found=None
        for x in (a,(-inv(a,s))%s):
          if found: break
          for u in forms(rcf(x,s)):
            if found: break
            for i in range(1,len(u)-1):
              A=u[:i]; m=u[i]; B=u[i+1:]
              VA=variants(A); VB=variants(B)
              for (kb,_),FB in VB.items():
                for (ka,_),FA in VA.items():
                  for order in ('BA','AB'):
                    w=FB+[m]+FA if order=='BA' else FA+[m]+FB
                    y=cf2frac(w)
                    if y.denominator==s and y.numerator%s in target:
                        found=(order,kb,ka); break
                  if found: break
                if found: break
              if found: break
        st[bool(found)]+=1
        if found: rulestat[found]+=1
        else:
            unexpall.append((s,a,b))
            if len(unexp)<15: unexp.append((s,a,b))
print(st); print(rulestat.most_common(12)); print(unexp)
open(sys.argv[3],"w").write("\n".join(" ".join(map(str,x)) for x in unexpall))
