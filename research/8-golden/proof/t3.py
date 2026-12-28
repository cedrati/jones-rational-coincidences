from lib import imul
import itertools
def inv(A): (a,b),(c,d)=A; return ((d,-b),(-c,a))
def bar(A): (a,b),(c,d)=A; return ((a,-b),(-c,d))
U=((0,-1),(1,1))
R=range(-12,13)
sols={}
for p,q,r,t in itertools.product(R,R,R,R):
    if p*t-q*r!=1: continue
    g=((p,q),(r,t)); M=imul(imul(g,U),inv(bar(g)))
    (a,b),(s,d)=M
    if s>0 and 0<a<s and d==a+1 and s<60: sols.setdefault((s,a),[]).append(g)
for k in sorted(sols)[:12]:
    print(k, sols[k][:6])
