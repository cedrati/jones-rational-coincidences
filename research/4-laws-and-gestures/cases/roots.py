# values of J and Sigma at u=zeta_{2n}, n=2..6, as functions of gamma mod n
import cmath
from ql import *
from math import gcd
from collections import defaultdict
def val(p,z): return sum(c*z**e for e,c in p.items())
res={}
for n in [2,3,4,5,6]:
    z=cmath.exp(1j*cmath.pi/n)
    tabJ=defaultdict(set); tabS=defaultdict(set)
    for s in range(2,90):
        for a in range(1,s):
            if gcd(a,s)!=1: continue
            _,_,C,D,J=entries(a,s); ai=pow(a,-1,s)
            key=(a%n,s%n,ai%n)
            tabJ[key].add(round(abs(val(J,z)),6)); tabS[key].add(round(abs(val(C,z)),6))
    amb=[k for k in tabJ if len(tabJ[k])>1 or len(tabS[k])>1]
    print('n=%d keys %d, ambiguous(|.| not function of gamma mod n): %d'%(n,len(tabJ),len(amb)))
    res[n]=(tabJ,tabS)
    if n<=5:
        bys=defaultdict(lambda:(set(),set()))
        for k in tabJ: bys[k[1]][0].update(tabJ[k]); bys[k[1]][1].update(tabS[k])
        for r in sorted(bys): print('   s=%d mod %d : |J| in %s ; |Sigma| in %s ; common: %s'%(r,n,sorted(bys[r][0]),sorted(bys[r][1]),sorted(bys[r][0]&bys[r][1])))
