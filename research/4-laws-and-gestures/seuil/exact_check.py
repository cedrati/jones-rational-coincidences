"""Check exact identity: -2p V'(-1)/V(-1) = q+qb + p*(mindeg V+maxdeg V-1), and Lambda formula; span=2*sum(a)"""
from omega import *
import random,sys
def inv(p,q):
    a=cf(q,p)[1:]; alt=sum(v*(-1)**i for i,v in enumerate(a))
    Lam=alt-2-(1 if len(a)%2 else -1)-3*sigma(p,q)
    return sum(a),q+pow(q,-1,p),Lam
def fromJ(J):
    p=sum(J.values())
    Ji=sum(c*(1j)**k for k,c in J.items()); dJi=sum(c*k*(1j)**(k-1) for k,c in J.items())
    e=round((1j*dJi/Ji).real)
    mn=(min(J)-e)//2; mx=(max(J)-e)//2
    O=Omega_from_J(J); assert O.denominator==1
    return (max(J)-min(J))//2, int(O)-p*(mn+mx-1), mn+mx-1
tests=[(p,q) for p in range(3,int(sys.argv[1]),2) for q in range(1,p) if gcd(p,q)==1]
random.seed(2)
while len(tests)<len(tests)+0 or True:
    break
extra=[]
while len(extra)<int(sys.argv[2]):
    p=random.randrange(1001,20000,2);q=random.randrange(1,p)
    if gcd(p,q)==1: extra.append((p,q))
n=0
for p,q in tests+extra:
    a=fromJ(jones(p,q)); b=inv(p,q)
    assert a==b,(p,q,a,b)
    qb=pow(q,-1,p); assert inv(p,qb)==b
    m=inv(p,p-q); assert m==(b[0],2*p-b[1],-b[2]-2),(p,q,m,b)
    n+=1
print("OK",n)
