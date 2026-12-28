# candidate pairs for s=p*q passing N, sigma1 ; test which cyclotomic residues separate them
import sys
from lib import Spoly, digits
from flint import fmpz_poly
from math import gcd
from sympy import isprime, cyclotomic_poly, Symbol
x=Symbol('x')
def cyc(d): return fmpz_poly([int(c) for c in reversed(cyclotomic_poly(d,x).as_poly().all_coeffs())])
p=int(sys.argv[1]); Qmax=int(sys.argv[2]); ds=[int(t) for t in sys.argv[3].split(',')]
C={d:cyc(d) for d in ds}
C33=cyc(3)**2
for Q in range(5,Qmax):
    if not isprime(Q) or Q==p: continue
    s=p*Q
    inv={}
    data={}
    for a in range(1,s):
        if gcd(a,s)!=1: continue
        ai=pow(a,-1,s)
        if a> (s-ai)%s: continue   # rep of {a,-1/a}
        S=Spoly(a,s)
        data[a]=(S.degree(), ai-a, S)
    keys=sorted(data)
    npass=0; eq=0; res={d:0 for d in ds}; r33=0
    for i,a in enumerate(keys):
        for b in keys[i+1:]:
            if data[a][:2]!=data[b][:2]: continue
            npass+=1
            Sa,Sb=data[a][2],data[b][2]
            if Sa==Sb: eq+=1; continue
            for d in ds:
                if (Sa-Sb)%C[d]==0: res[d]+=1
            if (Sa-Sb)%C33==0: r33+=1
    print(Q, Q%(p*p), "pass(N,s1)=",npass,"eqS=",eq, "nonEq but equal mod Phi_d:",res, "mod Phi3^2:",r33, flush=True)
