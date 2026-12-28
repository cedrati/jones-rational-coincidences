import sys, time
sys.path.insert(0,'/home/claude/note52_audit_doree')
from core import *
from t_fam import J,Sg,unit
from math import gcd
t0=time.time(); res={'direct_gold':0,'direct_nongold':0,'mir_gold':0,'mir_nongold':0}; ex=[]
cong_mirror=0
for s in range(3,900):
    for a in range(2,s):
        if gcd(a,s)!=1 or gcd(a-1,s)!=1: continue
        j=J(a,s); S=Sg(a-1,s); g=(a*a+a-1)%s==0
        if unit(j,S): res['direct_gold' if g else 'direct_nongold']+=1
        if unit(j,Lprime(S)):
            res['mir_gold' if g else 'mir_nongold']+=1
            if not g: ex.append((s,a))
        if (2*a**3-3*a*a+a-1)%s==0: cong_mirror+=1
    if time.time()-t0>480: print('stop at',s); break
print(res, ex[:10], 'congruence miroir satisfaite (nb a):',cong_mirror, '%.0fs'%(time.time()-t0))
