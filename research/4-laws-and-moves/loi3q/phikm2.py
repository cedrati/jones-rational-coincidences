import sys
from lib import Spoly
from math import gcd
from sympy import isprime, cyclotomic_poly, Symbol, Poly
from flint import fmpz_poly
from collections import defaultdict
p=int(sys.argv[1]); Qmin=int(sys.argv[2]); Qmax=int(sys.argv[3]); k=int(sys.argv[4]); M=int(sys.argv[5]); dd=int(sys.argv[6])
x=Symbol('x'); G=fmpz_poly([int(c) for c in Poly(cyclotomic_poly(dd,x),x).all_coeffs()][::-1])**k
tot=0; ntrue=0
for Q in range(Qmin,Qmax):
    if not isprime(Q) or p%Q==0: continue
    s=p*Q
    B=defaultdict(list)
    for a in range(1,s):
        if gcd(a,s)!=1 or a>(-pow(a,-1,s))%s: continue
        Sa=Spoly(a,s)
        B[tuple(int(c)%M if M else int(c) for c in (Sa%G).coeffs())].append((a,Sa))
    hit=[];tr=0
    for L in B.values():
        for i in range(len(L)):
            for j in range(i+1,len(L)):
                a,Sa=L[i]; b,Sb=L[j]
                if (a-b)%s==0 or (a*b+1)%s==0 or ((a-b)*(a*b+1))%s: continue
                if Sa!=Sb: hit.append((a,b))
                else: tr+=1
    bad=Q%(p*p) not in (1,p*p-1)
    if bad: tot+=len(hit)
    if bad and (hit or tr): print(Q,Q%(p*p),"false",len(hit),hit[:3],"true",tr,flush=True)
print("p",p,"Phi_%d^%d mod %d"%(dd,k,M),"Q in",Qmin,Qmax,"total false in bad classes",tot)
