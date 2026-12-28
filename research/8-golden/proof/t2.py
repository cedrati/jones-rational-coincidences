from lib import *
import random,time
cnt={}
t=time.time()
for s in range(2,1500):
    for a in golden_roots(s):
        r=unit(Jon(a,s),Sig(a-1,s)); rp=unit(Jon(a,s),prime(Sig(a-1,s)))
        key=(r is not None, rp is not None)
        cnt[key]=cnt.get(key,0)+1
        if r and s<200: print(s,a,r, 'N_{a-1}=',max(Sig(a-1,s)), 'k/N', r[1])
print(cnt,time.time()-t)
