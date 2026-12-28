from lam import *
from collections import Counter
def cfval(c):
    p,q=1,0
    for x in reversed(c): p,q=x*p+q,p
    return p,q
def test(A,B):
    s,a=cfval(A); s2,b=cfval(B)
    if s!=s2: return 'ds'
    for aa in {a%s,(-a)%s,pow(a,-1,s),(-pow(a,-1,s))%s}:
        for bb in {b%s,(-b)%s,pow(b,-1,s),(-pow(b,-1,s))%s}:
            l=lam_of(s,aa,bb)
            if l is not None: return ('ok',s,aa,bb)
    return 'no'
C=Counter(); ex=[]
for n in range(3,14):
    for x in range(1,n+2):
        for y in range(1,n+2):
            r=test([n,1,x,y,1,n],[n+1,y,1,x,n+1])
            key=(x+y-(n-1))
            C[(key, r if isinstance(r,str) else 'ok')]+=1
print(sorted(C.items()))
