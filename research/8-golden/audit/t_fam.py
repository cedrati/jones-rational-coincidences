import sys, time
sys.path.insert(0,'/home/claude/note52_audit_doree')
from core import *
from math import gcd
from collections import Counter
def ev(c):
    p,q=1,0
    for x in reversed(c): p,q=x*p+q,p
    return p,q
def J(a,s):
    A=Lrho(gam(a,s)); return Ladd(A[1][0],Lmul(DEL,A[1][1]),-1)
def Sg(a,s): return Lrho(gam(a,s))[1][0]
def unit(p,q):
    if len(p[1])!=len(q[1]) or not p[1]: return None
    for e in (1,-1):
        if [e*x for x in q[1]]==p[1]: return (e,p[0]-q[0])
    return None
def js(cJ,cS):
    s,a=ev(cJ); s2,b=ev(cS)
    if s!=s2: return 'diff_s'
    if gcd(a,s)!=1 or gcd(b,s)!=1: return 'gcd'
    j=J(a,s); S=Sg(b,s)
    r1=unit(j,S); r2=unit(j,Lprime(S))
    gold=(a*a+a-1)%s==0
    return ('ok' if (r1 or r2) else 'FAIL', 'direct' if r1 else ('miroir' if r2 else '-'), 'doré' if gold else 'non-doré', r1 or r2)
C=Counter(); ex={}
for n in range(2,40):
    r=js([n,1,n,n],[n+2,n-1,n+1]); C['F1',r[:3] if isinstance(r,tuple) else r]+=1
    s,_=ev([n,1,n,n]); C['F1 s=n(n+1)^2+1',s==n*(n+1)**2+1]+=1
    ex.setdefault('F1',[]).append((s,r[3] if isinstance(r,tuple) else r))
for n in range(3,40):
    r=js([n,n-2,1,n-2],[n-1,n+1,n-2]); C['F2',r[:3] if isinstance(r,tuple) else r]+=1
for p in range(2,16):
    for k in range(1,16):
        r=js([p,k,1,k+p-1,1,p-1],[p,k+p+1,k,1,p-1]); C['F3',r[:3] if isinstance(r,tuple) else r]+=1
        if isinstance(r,tuple):
            s,a=ev([p,k,1,k+p-1,1,p-1]); _,b=ev([p,k+p+1,k,1,p-1])
            C['F3 b≡a+p',(b-a-p)%s==0]+=1
for k,v in sorted(C.items(),key=str): print(k,v)
print(ex['F1'][:6])
print('F3 dorés:',[(p,k,ev([p,k,1,k+p-1,1,p-1])) for p in range(2,16) for k in range(1,16) if (lambda s,a:(a*a+a-1)%s==0)(*ev([p,k,1,k+p-1,1,p-1]))])
