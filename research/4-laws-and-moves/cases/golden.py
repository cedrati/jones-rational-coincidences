from ql import *
from math import gcd
import sympy
def orbit(a,s):
    i=pow(a,-1,s); return {a%s,(-a)%s,i,(-i)%s}
res={'eq':0,'neq':0}; fails=[]
for s in range(5,700):
    roots=[a for a in range(1,s) if (a*a+a-1)%s==0 and gcd(a,s)==1 and gcd(a-1,s)==1]
    for a in roots:
        if a==1: continue
        Ja=norm(entries(a,s)[4]); Sb=norm(entries((a-1)%s,s)[2])
        if Ja==Sb: res['eq']+=1
        else:
            res['neq']+=1
            if len(fails)<10: fails.append((s,a))
print(res, 'first failures', fails)
