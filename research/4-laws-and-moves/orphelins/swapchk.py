# does a pair fit a swap [A,m,B] ~ [F(B),m,G(A)] with F,G in {id (any CF writing), x->1-x}?
import sys
from fractions import Fraction as Fr
from lib import rcf, inv
def val(c):
    x=Fr(0)
    for d in reversed(c): x=1/(d+x)
    return x
def forms(cf):
    out=[list(cf)]
    if cf[-1]>1: out.append(list(cf[:-1])+[cf[-1]-1,1])
    elif len(cf)>1: out.append(list(cf[:-2])+[cf[-2]+1])
    return out
def allf(a,s): return [f for x in (a,(-inv(a,s))%s,(s-a)%s,inv(a,s)) for f in forms(rcf(x,s))]
def check(s,a,b):
    hits=[]
    for u in allf(a,s):
        for v in allf(b,s):
            for i in range(len(u)):
                for j in range(len(v)):
                    if u[i]!=v[j]: continue
                    A,B=u[:i],u[i+1:]; A2,B2=v[:j],v[j+1:]
                    if not A or not B or not A2 or not B2: continue
                    vA,vB,vA2,vB2=val(A),val(B),val(A2),val(B2)
                    rel=lambda x,y: 'id' if x==y else ('1-x' if x==1-y else None)
                    r1,r2=rel(vA2,vB),rel(vB2,vA)
                    if r1 and r2: hits.append((u,i,v,j,r1,r2,vA.denominator,vB.denominator))
    return hits
if __name__=="__main__":
    n=0;tot=0
    for l in open(sys.argv[1]):
        s,a,b=map(int,l.split()[:3]); tot+=1
        h=check(s,a,b); n+=bool(h)
        if len(sys.argv)>2: print(s,a,b,h[:2])
    print('swap-explained',n,'of',tot)
