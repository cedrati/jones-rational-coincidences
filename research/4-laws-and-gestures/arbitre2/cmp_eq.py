import sys,re
from itertools import combinations
L=int(sys.argv[1]); smax=int(sys.argv[2]); f=sys.argv[3]
def rep(a,s): return min(a%s,(-pow(a,-1,s))%s)
from sympy import isprime
ref=set()
for l in open('research/2-composite-denominators/eq12000.txt'):
    x=list(map(int,l.split())); s=x[0]
    if s%L or s>=smax or not isprime(s//L) or s//L==L: continue
    r=sorted({rep(a,s) for a in x[1:]})
    for a,b in combinations(r,2): ref.add((s,a,b))
mine=set()
for l in open(f):
    m=re.match(r'EQ s=(\d+) q=\d+ qmodL2=\d+ a=(\d+) b=(\d+)',l)
    if m:
        s,a,b=map(int,m.groups())
        if s<smax: mine.add((s,)+tuple(sorted((rep(a,s),rep(b,s)))))
print('ref pairs',len(ref),'mine',len(mine),'ref-mine',sorted(ref-mine)[:5],'mine-ref',sorted(mine-ref)[:5])
