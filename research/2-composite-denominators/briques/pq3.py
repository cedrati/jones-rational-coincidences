from sympy import primerange
from collections import Counter, defaultdict
cls=[list(map(int,l.split())) for l in open('../eq12000.txt')]
S=Counter(c[0] for c in cls)
def show(p,m):
    c=defaultdict(lambda:[0,0])
    for q in primerange(p+1,12000//p):
        if q%p==0: continue
        c[q%m][1]+=1; c[q%m][0]+= (p*q in S)
    full=[k for k,v in c.items() if v[0]==v[1]]; none=[k for k,v in c.items() if v[0]==0]; part=[(k,tuple(v)) for k,v in c.items() if 0<v[0]<v[1]]
    print(p,m,"all:",sorted(full),"none:",len(none),"partial:",sorted(part)[:20])
for m in [9,27,81]: show(3,m)
for m in [11,121]: show(11,m)
for m in [13,169]: show(13,m)
for m in [17,19*19]: show(17,m); show(19,m)
show(5,25)
