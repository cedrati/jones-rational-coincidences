import gzip, itertools, sys
from math import gcd
from sympy import factorint
def sq_set(p):
    return {x*x % p for x in range(p) if gcd(x,p)==1}
stats=dict(pairs=0,noteA_signed=0,noteA_any=0,orient_sq=0,he=0,homeo=0,mirror_rel=0)
cache={}
bad=[]
for line in gzip.open('/home/claude/jones/census/coincidences.txt.gz','rt'):
    a=line.split(); p=int(a[0]); qs=[int(x) for x in a[1:]]
    if p not in cache: cache[p]=sq_set(p)
    S=cache[p]
    for q,r in itertools.combinations(qs,2):
        stats['pairs']+=1
        qq,rr=q%p,r%p
        inv=lambda x: pow(x,-1,p)
        if (rr-qq)*(qq*rr-1)%p==0: stats['noteA_signed']+=1
        else: bad.append((p,q,r))
        if any((x-qq)*(qq*x-1)%p==0 for x in (rr,-rr%p)): stats['noteA_any']+=1
        if qq*rr%p in S: stats['orient_sq']+=1
        if qq*rr%p in S or (-qq*rr)%p in S: stats['he']+=1
        if rr in {qq,(-qq)%p,inv(qq),(-inv(qq))%p}: stats['homeo']+=1
        if rr in {(-qq)%p,(-inv(qq))%p}: stats['mirror_rel']+=1
print(stats); print('noteA signed failures (first 10):',bad[:10], len(bad))
