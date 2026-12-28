# For s=p*Q, all nontrivial-split pairs (a,b) (reps a<=-1/a), test equality of S mod (ell^e, (q-1)^k) and mod Phi_d
import sys
from lib import Spoly
from math import gcd, comb
from sympy import isprime
p=int(sys.argv[1]); Qmax=int(sys.argv[2]); ell=int(sys.argv[3]); E=int(sys.argv[4]); K=int(sys.argv[5])
def taylor(S,K,mod):
    c=[int(t) for t in S.coeffs()]
    return tuple(sum(ci*comb(i,j) for i,ci in enumerate(c))%mod for j in range(K))
for Q in range(5,Qmax):
    if not isprime(Q) or Q==p: continue
    s=p*Q
    reps=[a for a in range(1,s) if gcd(a,s)==1 and a<=(-pow(a,-1,s))%s]
    T={a:taylor(Spoly(a,s),K,ell**E) for a in reps}
    Nn={a:Spoly(a,s).degree() for a in reps}
    hit=[];hitN=[]
    for i,a in enumerate(reps):
        for b in reps[i+1:]:
            if (a-b)%s==0 or (a*b+1)%s==0: continue
            if ((a-b)*(a*b+1))%s: continue
            if T[a]==T[b]:
                hit.append((a,b))
                if Nn[a]==Nn[b] and pow(a,-1,s)-a==pow(b,-1,s)-b: hitN.append((a,b))
    print(Q,Q%(p*p),"split pairs equal mod (%d^%d,(q-1)^%d):"%(ell,E,K),len(hit)," +N,s1:",len(hitN),hitN[:3],flush=True)
