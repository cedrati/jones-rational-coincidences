# Vérification indépendante : formules fermées (s,a,b) -> gam (Euclide, lib.py) -> J, Sigma exacts.
import sys,random; sys.path.insert(0,'/home/claude/note50_doree')
from lib import *
def sab(p,k):
    m,n=k+1,k+p+1; s=p*p*m*n-1; a=n*(p*m-1); b=m*(p*n-1); assert b==a+p; return s,a,b
def ev(c):
    P,Q=1,0
    for x in reversed(c): P,Q=x*P+Q,P
    return P,Q
def tor(p): # lambda = -(u^p + u^-2 [p-1])
    return add({p:-1}, sc(qn(p-1),-1,-2))
n=ok=okl=okcf=0
pairs=[(p,k) for p in range(2,200) for k in range(1,20000) if sab(p,k)[0]<20000]
random.seed(1)
pairs+= [(random.randint(2,400),random.randint(1,400)) for _ in range(60)]+[(2,3000),(1000,1),(300,500)]
for p,k in pairs:
    s,a,b=sab(p,k); n+=1
    assert ev([p,k,1,k+p-1,1,p-1])==(s,a) and ev([p,k+p+1,k,1,p-1])==(s,b); okcf+=1
    MA=rho(gam(a,s)); MB=rho(gam(b,s))
    J=add(MA[1][0],mul(DEL,MA[1][1]),-1)
    if J==sc(MB[1][0],1,-1): ok+=1
    top=add(MA[0][0],mul(DEL,MA[0][1]),-1)
    if add(top,sc(MB[0][0],1,-1),-1)==tor(p): okl+=1
print('instances',n,'(s<20000:',n-63,') CF ok',okcf,' J=u^-1 Sig exact',ok,' top row lambda ok',okl)
