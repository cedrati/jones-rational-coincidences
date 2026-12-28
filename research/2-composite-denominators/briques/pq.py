from sympy import factorint, primerange
from collections import Counter, defaultdict
cls=[list(map(int,l.split())) for l in open('../eq12000.txt')]
S=Counter(c[0] for c in cls)
have=defaultdict(lambda:[0,0]); ncl=defaultdict(int)
for s in range(6,12000):
    f=factorint(s)
    if len(f)==2 and all(e==1 for e in f.values()):
        p=min(f); have[p][1]+=1
        if s in S: have[p][0]+=1; ncl[p]+=S[s]
for p in sorted(have):
    if have[p][1]>0 and p<120: print(p, "have",have[p][0],"of",have[p][1], "classes",ncl[p])
# for pq: list s=pq with p min, that lack coincidences, p>=3
miss=defaultdict(list)
for s in range(6,12000):
    f=factorint(s)
    if len(f)==2 and all(e==1 for e in f.values()) and s not in S: miss[min(f)].append(s)
for p in [2,3,5,7,11,13,17,19,23,29,31]: print(p, miss[p][:25], len(miss[p]))
