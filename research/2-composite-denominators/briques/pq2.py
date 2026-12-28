from sympy import factorint, primerange
from collections import Counter, defaultdict
cls=[list(map(int,l.split())) for l in open('../eq12000.txt')]
S=Counter(c[0] for c in cls)
for p in [3,5,7,11]:
  for m in [4,8,12,5,3,7,24,20,60]:
    c=defaultdict(lambda:[0,0])
    for q in primerange(p+1,12000//p):
        c[q%m][1]+=1; c[q%m][0]+= (p*q in S)
    print(p,m,dict(sorted((k,tuple(v)) for k,v in c.items())))
print([q for q in primerange(6,2400) if 5*q in S])
