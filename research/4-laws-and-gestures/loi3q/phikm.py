import sys
from lib import Spoly
from math import gcd
from sympy import isprime
from flint import fmpz_poly
p=int(sys.argv[1]); Qmax=int(sys.argv[2]); k=int(sys.argv[3]); M=int(sys.argv[4]); dd=int(sys.argv[5])
from sympy import cyclotomic_poly, Symbol, Poly
x=Symbol('x'); G=fmpz_poly([int(c) for c in Poly(cyclotomic_poly(dd,x),x).all_coeffs()][::-1])**k
tot=0;totgood=0
for Q in range(3,Qmax):
    if not isprime(Q) or Q==p or (p%Q==0): continue
    s=p*Q
    reps=[a for a in range(1,s) if gcd(a,s)==1 and a<=(-pow(a,-1,s))%s]
    S={a:Spoly(a,s) for a in reps}; R={a:tuple(int(c)%M if M else int(c) for c in (S[a]%G).coeffs()) for a in reps}
    hit=[]
    for i,a in enumerate(reps):
        for b in reps[i+1:]:
            if (a-b)%s==0 or (a*b+1)%s==0 or ((a-b)*(a*b+1))%s: continue
            if R[a]==R[b] and S[a]!=S[b]: hit.append((a,b))
    if Q%(p*p) not in (1,p*p-1): tot+=len(hit); totgood+=0
    if Q%(p*p) not in (1,p*p-1) and hit: print(Q,Q%(p*p),len(hit),hit[:3])
print("p",p,"Phi_%d^%d mod %d"%(dd,k,M),"total false in bad classes",tot)
