import sys; sys.path.insert(0,'/home/claude/note50_doree')
from lib import *
def ev(c):
    p,q=1,0
    for x in reversed(c): p,q=x*p+q,p
    return p,q
from collections import Counter
C=Counter(); rows=[]
N=int(sys.argv[1])
for p in range(2,N+1):
  for k in range(1,N+1):
    s,a=ev([p,k,1,k+p-1,1,p-1]); s2,b=ev([p,k+p+1,k,1,p-1])
    assert s==s2
    J=Jon(a,s); S=Sig(b,s)
    r1=unit(J,S); r2=unit(J,prime(S))
    C[(r1 is not None, r2 is not None)]+=1
    rows.append((p,k,s,a,b,r1,r2,(a*a+a-1)%s==0, (b-a)%s, pow(a,-1,s)))
print(C)
for r in rows[:40]: print(r)
import pickle; pickle.dump(rows,open('rows%d.pkl'%N,'wb'))
