import sys; sys.path.insert(0,'/home/claude/note50_doree')
from lib import *
def Jtor(m):
    M=rho(((1,0),(m,1))); return add(M[1][0],mul(DEL,M[1][1]),-1)
# lambda_p identification
ok=0
for p in range(2,40):
    lam=add({p:-1}, sc(qn(p-1),-1,-2))
    ok+= (lam==sc(Jtor(-p),1,-1)) and (lam==sc(prime(Jtor(p)),-1,-1))
print('lambda_p = u^-1 J(1,0;-p,1) = -u^-1 J(T(2,p))\' :',ok,'/38')
js=[l.split() for l in open('/home/claude/note50_doree/js.txt')]
cls={}
for t,s,x,y in js:
    s=int(s); cls.setdefault((s,norm(Jon(int(x),s))),[]).append((x,y))
fam={}
for p in range(2,60):
  for k in range(1,600):
    m_,n_=k+1,k+p+1; s=p*p*m_*n_-1
    if s<3000: fam[(s,norm(Jon(n_*(p*m_-1),s)))]='F3'
for n in range(2,20):
    s=n**3+2*n*n+n+1
    if s<3000: fam.setdefault((s,norm(Jon(n*n+n+1,s))),'F1')
for n in range(3,20):
    s=n**3-2*n*n+n-1
    if s<3000: fam.setdefault((s,norm(Jon(n*n-2*n,s))),'F2')
from collections import Counter
g=lambda s,x: (int(x)**2+int(x)-1)%s==0
C=Counter()
for key,v in cls.items():
    s=key[0]; gold=any(g(s,x) or g(s,str((-int(x))%s)) for x,_ in v)
    C[(('dore' if gold else 'non-dore'), fam.get(key,'-'))]+=1
print(len(cls),'classes JS (s<3000)'); print(C)
