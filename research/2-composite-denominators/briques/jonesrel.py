import gzip
from math import gcd
from collections import defaultdict
def kid(q,p):
    q%=p; i=pow(q,-1,p); return min(q,i,(-q)%p,(-i)%p)
J=defaultdict(list)  # p -> list of sets
for l in gzip.open('/home/claude/jones/census/coincidences.txt.gz','rt'):
    t=l.split(); p=int(t[0])
    if p>=12000: continue
    J[p].append(set(kid(abs(int(x)),p) for x in t[1:]))
cls=[list(map(int,l.split())) for l in open('../eq12000.txt')]
odd=0; both=0; partial=0; ex=[]
Spairs=0
for c in cls:
    s=c[0]
    if s%2==0: continue
    odd+=1
    ids=set(kid(a,s) for a in c[1:])
    hit=[g for g in J.get(s,[]) if len(ids&g)>=2]
    if hit: both+=1; ex.append((s,c[1:],hit))
print("odd-s S classes",odd,"also Jones twin (>=2 knots shared):",both)
print(ex[:10])
# reverse: Jones twin groups whose knots share S? and same p set overlap
Sp=set(c[0] for c in cls); Jp=set(J)
print("odd s with S-coinc:",len([s for s in Sp if s%2]),"p with Jones twins <12000:",len(Jp),"intersection:",len(Jp&Sp))
print("first Jones p:",sorted(Jp)[:30])
print("first odd S s:",sorted(s for s in Sp if s%2)[:30])
