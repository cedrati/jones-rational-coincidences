"""Lemma (computed): for 0<q<p, g=[[-q,b],[p,p-qb]], J(g) has exponents in [-c,c] with both ends attained,
c = sum of regular CF digits of p/q; and J'(1) = q-d = q+qb-p (proved). Hence centered slope = q+qb-p."""
import random,sys
from jl import rho, divd, neg, mat, cf
from math import gcd
def Jraw(p,q):
    g=mat(p,q); M,n=rho(g); return divd(neg(M[3]),n-1), g
tests=[(p,q) for p in range(3,int(sys.argv[1]),2) for q in range(1,p) if gcd(p,q)==1]
random.seed(7)
while len(tests)<int(sys.argv[2]):
    p=random.randrange(401,20000,2);q=random.randrange(1,p)
    if gcd(p,q)==1: tests.append((p,q))
bad=0
for p,q in tests:
    J,g=Jraw(p,q); c=sum(cf(p,q)); qb=pow(q,-1,p)
    ok = sum(J.values())==p and min(J)==-c and max(J)==c and sum(k*v for k,v in J.items())==q-g[3]==q+qb-p
    if not ok: bad+=1; print("FAIL",p,q,min(J),max(J),c,sum(J.values()))
print(len(tests),"knots, failures",bad)
