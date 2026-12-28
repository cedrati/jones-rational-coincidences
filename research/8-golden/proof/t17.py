from lib import *
def ev(c):
    p,q=1,0
    for x in reversed(c): p,q=x*p+q,p
    return p,q
def js(cJ,cS):
    s,a=ev(cJ); s2,b=ev(cS)
    if s!=s2: return 'diff s'
    J=Jon(a,s); S=Sig(b,s)
    return bool(unit(J,S) or unit(J,prime(S)))
from collections import Counter
C=Counter()
for n in range(2,30): C['F1',js([n,1,n,n],[n+2,n-1,n+1])]+=1
for n in range(3,30): C['F2',js([n,n-2,1,n-2],[n-1,n+1,n-2])]+=1
for p in range(2,12):
    for k in range(1,12): C['F3',js([p,k,1,k+p-1,1,p-1],[p,k+p+1,k,1,p-1])]+=1
print(C)
