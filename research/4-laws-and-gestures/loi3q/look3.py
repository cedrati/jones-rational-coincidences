from sympy import isprime
from lib import Spoly, rcf
from math import gcd
rows=[]
for line in open('research/2-composite-denominators/eq12000.txt'):
    t=list(map(int,line.split())); s=t[0]
    if s%3 or not isprime(s//3) or s//3==3: continue
    q=s//3
    rows.append((s,t[1:]))
print(len(rows))
for s,cl in rows[:25]:
    q=s//3
    for i in range(len(cl)):
        for j in range(i+1,len(cl)):
            a,b=cl[i],cl[j]
            typ='3|a-b' if (a-b)%3==0 else '3|ab+1'
            print(s,q%9,a,b,typ,'N',Spoly(a,s).degree(),'s1',pow(a,-1,s)-a,'cf',rcf(a,s),rcf(b,s))
