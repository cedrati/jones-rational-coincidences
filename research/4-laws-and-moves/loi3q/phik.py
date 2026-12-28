import sys
from lib import Spoly
from math import gcd
from sympy import isprime
from flint import fmpz_poly
p=int(sys.argv[1]); Qmax=int(sys.argv[2]); k=int(sys.argv[3]); useN=int(sys.argv[4]); base=sys.argv[5]
F={'3':fmpz_poly([1,1,1]),'6':fmpz_poly([1,-1,1]),'1':fmpz_poly([-1,1]),'2':fmpz_poly([1,1]),'4':fmpz_poly([1,0,1]),'5':fmpz_poly([1,1,1,1,1])}
G=fmpz_poly([1])
for b in base.split(','): G=G*F[b]
G=G**k
tot=0
for Q in range(5,Qmax):
    if not isprime(Q) or Q==p: continue
    s=p*Q
    reps=[a for a in range(1,s) if gcd(a,s)==1 and a<=(-pow(a,-1,s))%s]
    S={a:Spoly(a,s) for a in reps}; R={a:S[a]%G for a in reps}
    hit=[]
    for i,a in enumerate(reps):
        for b in reps[i+1:]:
            if (a-b)%s==0 or (a*b+1)%s==0 or ((a-b)*(a*b+1))%s: continue
            if useN and S[a].degree()!=S[b].degree(): continue
            if R[a]==R[b] and S[a]!=S[b]: hit.append((a,b))
    if Q%(p*p) not in (1,p*p-1): tot+=len(hit)
    if Q%(p*p) not in (1,p*p-1) and hit: print(Q,Q%(p*p),len(hit),hit[:3])
print("base",base,"k",k,"N",useN,"total false",tot)
