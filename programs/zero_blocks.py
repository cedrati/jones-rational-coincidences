"""Blocks with alpha = 0 in the pivot template. Exact computations."""
import random
from fractions import Fraction as F
from math import gcd
from laurent import *
M=product
def Jn(s):
    m=M(s);return pl(m[0],mu({-1:-1,1:1},m[2]))
al=lambda s:M(s)[0];pr=lambda p:{-i:x for i,x in p.items()}
piv=lambda s,t:pl(mu(al(s),pr(al(t))),mu(pr(al(s)),al(t),-1))=={}
def frac(s):# (p,q), p>0 ; n_k - 1/(...)
    p,q=1,0
    for n in reversed(s):p,q=n*p-q,p
    if p<0:p,q=-p,-q
    return p,q%p if p else q
def same(a,b):
    (p,q),(r,s)=a,b;return p==r and p>0 and (q==s or q*s%p==1%p)
C0=lambda n:(0,n,0)
tw=lambda s:list(M(s)[1])[0] # a block with alpha = 0 is +-B_0 B_n B_0 (Lemma 7.6); this reads n
def show(n0,d1,n1,d2,n2):
    g=n0+(d1,)+n1+(d2,)+n2;h=n2+(d2,)+n1+(d1,)+n0;a,b=frac(g),frac(h)
    print("  %s -> %s : %d/%d and %d/%d | same knot %s | same Jones %s | pivoting: n0,n1 %s; n1,n2 %s; n0,n2 %s"%(g,h,*a,*b,same(a,b),ky(Jn(g))==ky(Jn(h)),piv(n0,n1),piv(n1,n2),piv(n0,n2)))
print("1. the example of the audit");show((-3,),-4,C0(4),-1,(-1,-2,2))
print("2. the same blocks with other twists")
for d1,d2 in((-4,-2),(-4,0),(1,2)):show((-3,),d1,C0(4),d2,(-1,-2,2))
print("3. the simplest failure found")
best=None
for a in range(1,5):
    for x in range(-4,5):
        for y in range(-4,5):
            if x and y and not piv((a,),(x,y)):
                for d in range(-3,4):
                    g=(a,d,0,0,0,0,x,y);h=(x,y,0,0,0,d,a);p,q=frac(g)
                    if p%2 and p>1 and ky(Jn(g))!=ky(Jn(h)) and (best is None or p<best[0]):best=(p,a,d,x,y)
p,a,d,x,y=best;show((a,),d,C0(0),0,(x,y))
print("4. random chains n0 ~ zero block ~ n2 where n0 and n2 are not pivoting")
rng=random.Random(1);t=bad=0
while t<2000:
    n0=tuple(rng.randint(-4,4) for _ in range(rng.randint(1,3)));n2=tuple(rng.randint(-4,4) for _ in range(rng.randint(1,3)))
    if not al(n0) or not al(n2) or piv(n0,n2):continue
    n=rng.randint(-4,4);d1,d2=rng.randint(-4,4),rng.randint(-4,4);g=n0+(d1,)+C0(n)+(d2,)+n2;h=n2+(d2,)+C0(n)+(d1,)+n0
    if frac(g)[0]%2==0:continue
    t+=1;bad+=ky(Jn(g))!=ky(Jn(h))
print("   Jones polynomial changed in %d of %d"%(bad,t))
print("5. random moves where ALL pairs are pivoting, zero blocks included: they are the moves without zero blocks")
t=ok=0
while t<500:
    n=tuple(rng.randint(-3,3) for _ in range(rng.randint(1,3)))
    if not al(n):continue
    st=tuple(-v for v in n[::-1]);k=rng.randint(2,4);bl=[rng.choice([n,st,C0(rng.randint(-3,3)),n+(rng.randint(-3,3),)+n]) for _ in range(k+1)];d=[rng.randint(-3,3) for _ in range(k)]
    assert all(piv(a,b) for a in bl for b in bl)
    w=lambda b,d:sum(((x,)+b_ for x,b_ in zip(d,b[1:])),b[0])
    g,h=w(bl,d),w(bl[::-1],d[::-1])
    # merge zero blocks (0,n,0) into twists
    def merge(b,d):
        b,d=list(b),list(d);z=lambda x:not al(x)
        while b and z(b[0]) and len(b)>1:b.pop(0);d.pop(0)
        while b and z(b[-1]) and len(b)>1:b.pop();d.pop()
        i=1
        while i<len(b)-1:
            if z(b[i]):d[i-1:i+1]=[d[i-1]+tw(b[i])+d[i]];b.pop(i)
            else:i+=1
        return b,d
    b2,d2=merge(bl,d)
    if len(b2)==1 and not al(b2[0]):continue
    if frac(g)[0]==0 or frac(h)[0]==0:continue  # numerator 0: not a knot
    g2,h2=w(b2,d2),w(b2[::-1],d2[::-1]);t+=1;ok+=ky(Jn(g))==ky(Jn(h)) and same(frac(g),frac(g2)) and same(frac(h),frac(h2))
print("   agree: %d of %d"%(ok,t))
