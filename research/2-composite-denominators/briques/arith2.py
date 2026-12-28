from sympy import factorint, isprime, primerange
from collections import Counter
from itertools import combinations
cls=[list(map(int,l.split())) for l in open('../eq12000.txt')]
S=Counter(c[0] for c in cls)
# s = 2^k * p
for k in range(1,6):
    tot=have=0; ex=[]
    for p in primerange(3,12000//2**k):
        s=2**k*p; tot+=1
        if s in S: have+=1; ex.append(p)
    print("2^%d*p"%k, have,"/",tot, ex[:12])
# s=p^2 l=1 mod 4 list which have
print("p^2:",[(p,p*p in S) for p in primerange(3,110) if p%4==1])
# odd s=pq: split categories
cat=Counter()
for c in cls:
    s=c[0]; f=factorint(s)
    if len(f)!=2 or any(e>1 for e in f.values()) or s%2==0: continue
    for a,b in combinations(c[1:],2):
        tags=[]
        for l in sorted(f):
            A=(a-b)%l==0; B=(a*b+1)%l==0
            tags.append('D' if A and not B else 'P' if B and not A else 'DP')
        cat[tuple(sorted(tags))]+=1
print("odd pq split:",cat)
# p=3 rule check: s=3q has coinc iff q=+-1 mod 9 ; p=5 iff q=+-1 mod 25; p=7 iff q mod 7 in {1,2,5,6}
for p,mod,res in ((3,9,{1,8}),(5,25,{1,24}),(7,7,{1,2,5,6})):
    viol=[q for q in primerange(p+1,12000//p+1) if p*q<12000 and ((p*q in S)!=(q%mod in res))]
    print(p,"rule violations:",viol[:10],len(viol))
