# Is Sigma_a(u) mod (Phi_9(q), 3^E) [u^2=q, u=zeta_18] a function of gamma_a mod L ?
# work in Z[x]/(Phi_18(x)) with x=u. Sigma = u^{-N} S(u^2). Represent u^{-N} = u^{18k-N}.
import sys
from lib import Spoly
from math import gcd
from flint import fmpz_poly
from collections import defaultdict
E=int(sys.argv[1]); L=int(sys.argv[2]); smax=int(sys.argv[3])
phi18=fmpz_poly([1,-1,0,1,0,0,0,0,0,0,0,0,0])  # Phi_18 = x^6 - x^3 + 1
phi18=fmpz_poly([1,0,0,-1,0,0,1])
M=3**E
def red(P):
    r=P%phi18
    return tuple(int(c)%M for c in (list(r.coeffs())+[0]*6)[:6])
D=defaultdict(set)
for s in range(2,smax):
    for a in range(1,s):
        if gcd(a,s)!=1: continue
        S=Spoly(a,s); N=S.degree()
        c=[int(t) for t in S.coeffs()]
        P=fmpz_poly([0]*0+[0])
        # S(u^2)*u^{-N}: exponent 2j-N mod 18
        coeffs=[0]*18
        for j,cj in enumerate(c): coeffs[(2*j-N)%18]+=cj
        val=red(fmpz_poly(coeffs))
        ai=pow(a,-1,s); bb=(a*ai-1)//s
        key=(a%L,bb%L,s%L,ai%L)
        D[key].add(val)
bad=sum(1 for k in D if len(D[k])>1)
print("E",E,"L",L,"keys",len(D),"multivalued",bad)
