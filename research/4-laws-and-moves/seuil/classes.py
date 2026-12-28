import gzip
from collections import defaultdict, Counter
from sympy import factorint, primerange
from census_keys import pairs
def load_blocked():
    B1=set();B2=set()
    for l in open('/home/claude/jones/twins/obstruction/results.txt'):
        a,b=l.split('|'); k=tuple(map(int,a.split()))
        if b.count('DIFF')==2: B1.add(k)
    for l in open('/home/claude/jones/twins/finer/finer_results.txt'):
        a,b=l.split('|'); k=tuple(map(int,a.split()))
        if not b.strip().startswith('same'): B2.add(k)
    return B1,B2
B1,B2=load_blocked()
print(len(B1),len(B2),len(B1-B2),len(B2-B1))
P=defaultdict(list)
for p,a,b in pairs(): P[p].append((a,b))
stat=defaultdict(lambda:[0,0,0])
for p,L in P.items():
    f=factorint(p)
    if len(f)==2 and all(e==1 for e in f.values()):
        l=min(f); c='>=23' if l>=23 else l
        for a,b in L:
            stat[c][0]+=1; stat[c][1]+=(p,a,b) in B1; stat[c][2]+=(p,a,b) in B1 or (p,a,b) in B2
print(dict(stat))
O=defaultdict(int)
for l in open('/home/claude/jones/twins/obstruction/results.txt'):
    a,b=l.split('|'); O[tuple(map(int,a.split()))]=b.count('DIFF')
st=defaultdict(Counter)
for p,L in P.items():
    f=factorint(p)
    if len(f)==2 and all(e==1 for e in f.values()):
        l=min(f); c='>=23' if l>=23 else l
        for a,b in L: st[c][O[(p,a,b)]]+=1
print({k:dict(v) for k,v in st.items()})
print("17-blocked:",sorted(k for k in B1|B2 if k[0]%17==0 and len(factorint(k[0]))==2 and min(factorint(k[0]))==17 and max(factorint(k[0]).values())==1))
