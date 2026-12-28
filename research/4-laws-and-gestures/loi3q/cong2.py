import sys
from lib import Spoly
from math import gcd, comb
from collections import defaultdict
K=int(sys.argv[1]); Ls=[int(t) for t in sys.argv[2].split(',')]; smax=int(sys.argv[3])
# value of Sigma(u)=sum c_j u^{2j-N} in F_3[u]/(u+1)^K : substitute u=-1+t, u^{-1}= -(1-t)^{-1}... use exponent e mod 18 positive
def val(c,N):
    # sum c_j u^{e_j}, e_j=(2j-N) mod 18 ; u=-1+t ; u^e = sum_i C(e,i) t^i (-1)^{e-i}
    out=[0]*K
    for j,cj in enumerate(c):
        e=(2*j-N)%18
        for i in range(min(K,e+1)):
            out[i]+=cj*comb(e,i)*(-1)**(e-i)
    return tuple(x%3 for x in out)
data=[]
for s in range(2,smax):
    for a in range(1,s):
        if gcd(a,s)!=1: continue
        S=Spoly(a,s); c=[int(t) for t in S.coeffs()]; N=len(c)-1
        ai=pow(a,-1,s); bb=(a*ai-1)//s
        data.append(((a,bb,s,ai),val(c,N)))
for L in Ls:
    D=defaultdict(set)
    for g,v in data: D[tuple(x%L for x in g)].add(v)
    print("K",K,"L",L,"keys",len(D),"multivalued",sum(1 for k in D if len(D[k])>1))
