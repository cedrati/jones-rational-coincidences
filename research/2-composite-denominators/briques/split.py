from sympy import factorint
from collections import Counter
from itertools import combinations
cls=[list(map(int,l.split())) for l in open('../eq12000.txt')]
mixed=Counter(); ex=[]; patt=Counter(); npairs=0
twoadic=Counter()
for c in cls:
    s=c[0]; f=factorint(s)
    for a,b in combinations(c[1:],2):
        npairs+=1
        assert ((a-b)*(a*b+1))%s==0
        tags=[]
        for l,e in f.items():
            m=l**e; A=(a-b)%m==0; B=(a*b+1)%m==0
            t='D' if A and not B else 'P' if B and not A else 'both' if A and B else 'mix'
            if t in('mix','both'): mixed[(l,e,t)]+=1; 
            tags.append((l,e,t))
        patt[tuple(sorted(t for _,_,t in tags))]+=1
print("pairs",npairs)
print("mixed/both by prime power:",sorted(mixed.items())[:40])
print("patterns:",patt.most_common(20))
