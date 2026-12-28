from lib import *
P=[tuple(map(int,l.split()[1:])) for l in open('js.txt')]
def orb(a,s):
    i=pow(a,-1,s); return {a%s,(-a)%s,i,(-i)%s}
def inv(A): (a,b),(c,d)=A; return ((d,-b),(-c,a))
from collections import Counter
C=Counter(); rows=[]
for s,x,y in P:
    for a in sorted(orb(x,s)):
        for b in sorted(orb(y,s)):
            if unit(Jon(a,s),Sig(b,s))==(1,-1):
                ga=gam(a,s); gb=gam(b,s)
                X=imul(inv(ga),imul(((-1,0),(0,-1)),imul(gb,((1,-1),(0,1)))))
                astar=ga[1][1]; bstar=gb[1][1]
                rows.append((s,a,b,astar-a,bstar-b,X))
                C[(astar-a)]+=1
print(C.most_common(20))
for r in rows[:30]: print(r)
