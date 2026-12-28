from sympy import factorint
from collections import Counter
une=set(tuple(map(int,l.split())) for l in open('unexpl2.txt'))
allp=[l.split()[:3] for l in open('fam1_all.txt')]
st=Counter()
from lib import rcf
lenst=Counter()
for s,a,b in allp:
    s,a,b=int(s),int(a),int(b)
    f=factorint(s); mixed=False
    for l,e in f.items():
        m=l**e
        if (a-b)%m and (a*b+1)%m: mixed=True
        if l%4==1 and (a-b)%l==0 and (a*b+1)%l==0: mixed=True
    st[(mixed,(s,a,b) in une)]+=1
    if (s,a,b) in une: lenst[min(len(rcf(a,s)),len(rcf(-pow(a,-1,s),s)))]+=1
print(st); print(sorted(lenst.items()))
