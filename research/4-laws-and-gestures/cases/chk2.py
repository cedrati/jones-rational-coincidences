import random, importlib.util
from ql import *
from math import gcd
spec=importlib.util.spec_from_file_location('blib','research/2-composite-denominators/briques/lib.py'); bl=importlib.util.module_from_spec(spec); spec.loader.exec_module(bl)
L=[l.split() for l in open('c3000_pairs.txt') if l.startswith('JS')]
random.seed(1); smp=[x for x in L if int(x[1])<300]+random.sample(L,60)
ok=0
for t,s,a,b in smp:
    s,a,b=int(s),int(a),int(b)
    J=entries(a,s)[4]
    S=bl.Spoly(b,s).coeffs(); Sg=[int(c) for c in S]
    nJ=list(norm(J)); 
    # dense u-vector of Sigma: coefficients at even steps
    v=[]
    for c in Sg: v+= [c,0]
    v=v[:-1]
    ok+= (nJ==v)
print('JS pairs re-checked exactly (Jones via rho, S via KMRWY matrices):',ok,'/',len(smp))
# family s=n^2+n-1, J_n ~ Sigma_{n-1}
fam=[n for n in range(2,60) if n*n+n-1<3000 and norm(entries(n,n*n+n-1)[4])==norm(entries(n-1,n*n+n-1)[2])]
print('family n^2+n-1 holds for n in',fam[0],'..',fam[-1],len(fam))
# exponents of J vs N
def rcf(a,s):
    out=[]
    while s: out.append(a//s); a,s=s,a%s
    return out
stat={}
for s in range(3,200):
    for a in range(1,s):
        if gcd(a,s)!=1: continue
        C,D,J=entries(a,s)[2:5]
        N=max(C); lo,hi=min(J),max(J)
        stat.setdefault((hi-N),0); stat[hi-N]+=1
print('hi_J - N distribution:',stat)
