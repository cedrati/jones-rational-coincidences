import sys
from lib import Spoly
from math import gcd
from sympy import isprime, cyclotomic_poly, Symbol
from flint import fmpz_poly
x=Symbol('x')
def cyc(d): return fmpz_poly([int(c) for c in reversed(cyclotomic_poly(d,x).as_poly().all_coeffs())])
p=int(sys.argv[1]); Qmax=int(sys.argv[2]); d=int(sys.argv[3]); mode=sys.argv[4]  # mode: split, s1, N, Ns1
F=cyc(d)
for Q in range(5,Qmax):
    if not isprime(Q) or Q==p: continue
    s=p*Q
    reps=[a for a in range(1,s) if gcd(a,s)==1 and a<=(-pow(a,-1,s))%s]
    S={a:Spoly(a,s) for a in reps}
    R={a:S[a]%F for a in reps}
    hit=[];true=0
    for i,a in enumerate(reps):
        for b in reps[i+1:]:
            if (a-b)%s==0 or (a*b+1)%s==0 or ((a-b)*(a*b+1))%s: continue
            if 'N' in mode and S[a].degree()!=S[b].degree(): continue
            if 's1' in mode and pow(a,-1,s)-a!=pow(b,-1,s)-b: continue
            if R[a]==R[b]:
                if S[a]==S[b]: true+=1
                else: hit.append((a,b))
    print(Q,Q%(p*p),"true",true,"false",len(hit),hit[:4],flush=True)
