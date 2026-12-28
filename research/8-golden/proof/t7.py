from lib import *
import itertools, pickle
from collections import Counter, defaultdict
P=[tuple(map(int,l.split()[1:])) for l in open('js.txt')]
def orb(a,s):
    i=pow(a,-1,s); return {a%s,(-a)%s,i,(-i)%s}
golden=[];reps={}
for s,x,y in P:
    g=any((a*a+a-1)%s==0 and (a-1)%s in orb(y,s) for a in orb(x,s))
    R=[(a,b) for a in orb(x,s) for b in orb(y,s) if unit(Jon(a,s),Sig(b,s))==(1,-1)]
    reps[(s,x,y)]=(g,R)
pickle.dump(reps,open('reps.pkl','wb'))
rng=range(-4,5)
cnt=Counter(); where=defaultdict(set)
for (s,x,y),(g,R) in reps.items():
    if g: continue
    seen=set()
    for p,q,r,t in itertools.product(rng,rng,rng,rng):
        if p*t-q*r==0: continue
        for a,b in R:
            if (b*(r*a+t)-(p*a+q))%s==0 and gcd(r*a+t,s)==1:
                seen.add((p,q,r,t)); break
    for m in seen: cnt[m]+=1; where[m].add((s,x,y))
print(cnt.most_common(30))
# how many nongolden pairs covered by top maps
