from collections import defaultdict, Counter
from sympy import factorint
from census_keys import pairs
from classes import B1,B2
B=B1|B2
def cls(x,l):
    x%=l; xs=[x,pow(x,-1,l)]; xs+= [l-v for v in xs]; return min(xs)
res=defaultdict(Counter)
for p,a,b in pairs():
    f=factorint(p)
    if len(f)!=2 or max(f.values())>1: continue
    l,r=sorted(f)
    if l>31: continue
    qa=a%p; qb=b%p   # oriented: b may be negative => mirror
    # which prime divides q'-q / qq'-1
    t=[]
    for m in (l,r):
        t.append('d' if (qb-qa)%m==0 else ('i' if (qa*qb-1)%m==0 else '?'))
    # the prime that divides q'-q: there the two knots agree; parent = class of q mod the OTHER prime?
    key=(cls(qa,l), ''.join(t))
    res[l][key+(('B' if (p,a,b) in B else '-'),)]+=1
for l in sorted(res):
    print("l=",l, dict(sorted(res[l].items())))
