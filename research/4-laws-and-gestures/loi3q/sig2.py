import sys
from lib import Spoly
from math import gcd
from sympy import isprime
p=int(sys.argv[1]); Qmax=int(sys.argv[2]); m=int(sys.argv[3]); nm=int(sys.argv[4]); uses1=int(sys.argv[5])
tot=0
for Q in range(5,Qmax):
    if not isprime(Q) or Q==p: continue
    s=p*Q
    reps=[a for a in range(1,s) if gcd(a,s)==1 and a<=(-pow(a,-1,s))%s]
    inv={}
    for a in reps:
        S=Spoly(a,s); c=[int(t) for t in S.coeffs()]; N=len(c)-1
        s1=sum(ci*(2*j-N) for j,ci in enumerate(c)); s2=sum(ci*(2*j-N)**2 for j,ci in enumerate(c))
        inv[a]=(N%nm if nm else N, s1 if uses1 else 0, s2%m if m else s2, tuple(c))
    hit=[];true=0
    for i,a in enumerate(reps):
        for b in reps[i+1:]:
            if (a-b)%s==0 or (a*b+1)%s==0 or ((a-b)*(a*b+1))%s: continue
            if inv[a][:3]==inv[b][:3]:
                if inv[a][3]==inv[b][3]: true+=1
                else: hit.append((a,b))
    if Q%(p*p) not in (1,p*p-1): tot+=len(hit)
    if Q%(p*p) not in (1,p*p-1) and hit: print(Q,Q%(p*p),"true",true,"false",len(hit),hit[:4],flush=True)
print("total false (bad classes)",tot)
