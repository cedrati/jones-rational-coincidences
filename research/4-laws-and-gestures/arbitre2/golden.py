from mylib import *
from sympy.ntheory.residue_ntheory import sqrt_mod
import random, sys
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def test(s,a):
    c,_=J_noteA(s,(-a)%s); c=list(c)
    while c and c[0]==0: c.pop(0)
    while c and c[-1]==0: c.pop()
    assert all(x==0 for x in c[1::2]), 'odd exponents'
    j=normalize(fmpz_poly(c[0::2]))
    S1=tuple(int(x) for x in S((a-1)%s,s).coeffs())
    return j==S1, j==tuple(reversed(S1))
def roots(s):
    try: rs=sqrt_mod(5,s,all_roots=True)
    except Exception: return []
    out=set()
    for r in rs or []:
        a=((r-1)*pow(2,-1,s))%s
        if (a*a+a-1)%s==0: out.add(a)
    return sorted(out)
# exhaustive small range
tot=ok=okrev=0; fails=[]
for s in range(3,1500,2):
    for a in range(1,s):
        if (a*a+a-1)%s==0 and gcd(a-1,s)==1 and gcd(a,s)==1:
            e,r=test(s,a); tot+=1; ok+=e; okrev+=r
            if not e: fails.append((s,a))
print('exhaustive s<1500: cases',tot,'J_a==Sigma_{a-1}:',ok,'(mirror-equal:',okrev,') fails',fails[:10])
# random large s: products of random primes = +-1 mod 5, optionally times 5
from sympy import randprime
tot=ok=0; fails=[]; sizes=[]
while tot<150:
    k=random.choice([1,1,2,2,3])
    s=1
    for _ in range(k):
        while True:
            p=randprime(11,int(10**(random.uniform(1.5,5.5))))
            if p%5 in (1,4): break
        s*=p
    if random.random()<0.3: s*=5
    if s>3*10**6 or s<3000: continue
    rs=[a for a in roots(s) if gcd(a-1,s)==1]
    if not rs: continue
    a=random.choice(rs); e,_=test(s,a); tot+=1; ok+=e; sizes.append(s)
    if not e: fails.append((s,a))
print('random s in [3000,3e6]: cases',tot,'ok',ok,'fails',fails[:10],'max s',max(sizes))
# what if gcd(a-1,s)>1 ? (only possible when 5|s ... check)
ex=[(s,a) for s in range(3,3000,2) for a in roots(s) if gcd(a-1,s)>1][:5]
print('roots with gcd(a-1,s)>1 (s<3000):',ex)
