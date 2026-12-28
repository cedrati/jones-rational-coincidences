exec(open('conj12.py').read().split("# the published")[0])
from fractions import Fraction as F
from math import gcd
def ded(a,p):
    s=F(0)
    for k in range(1,p):
        x=F(k,p);y=F(a*k%p,p);s+=(x-F(1,2))*(y-F(1,2) if y else 0)
    return s
rows=[]
for p in (7,11,13,17,19,23,25,29,31):
    for a in range(1,p):
        if gcd(a,p)>1:continue
        S=RS(a+p,p)[1];d1=sum(i*c for i,c in enumerate(S));d2=sum(i*(i-1)*c for i,c in enumerate(S));deg=len(S)-1
        rows.append((p,a,F(d1),deg,ded(a,p),F(d2)))
# test: d1 - p*deg/2 = c * p*ded(a,p) + c2*(a+1/a)... search small linear relation with a + a^-1 mod p meaning: use x=a+ainv (integers 0..p-1) is not well defined over Q; use Dedekind
for p,a,d1,deg,s,d2 in rows[:12]:print(p,a,'S\'(1)=',d1,'deg',deg,'12p*s=',12*p*s, 'S\'(1)-p*deg/2=',d1-F(p*deg,2))
