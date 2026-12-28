from sympy import isprime
from collections import Counter
import sys
p=int(sys.argv[1])
C=Counter()
for line in open('research/2-composite-denominators/eq12000.txt'):
    t=list(map(int,line.split())); s=t[0]
    if s%p or not isprime(s//p) or s//p==p or (p==4 and s//p==2): continue
    q=s//p; cl=t[1:]
    for i in range(len(cl)):
        for j in range(i+1,len(cl)):
            a,b=cl[i],cl[j]
            for bb in (b,(-pow(b,-1,s))%s):
                if (a-bb)%p==0 and (a*bb+1)%q==0: C[('p|a-b',q%(p*p))]+=1
                if (a-bb)%q==0 and (a*bb+1)%p==0: C[('p|ab+1',q%(p*p))]+=1
print(sorted(C.items()))
