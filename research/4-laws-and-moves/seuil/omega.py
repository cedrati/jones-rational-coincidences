from sig import *
from sig2 import evencf_minus
import random, sys
def sigma(p,q): return -sum(1 if v>0 else -1 for v in evencf_minus(p,q))
def Omega(p,q): return 12*p*ded_fast(q,p)-3*p*sigma(p,q)
def Omega_from_J(J):
    p=sum(J.values())
    Ji=sum(c*(1j)**k for k,c in J.items()); dJi=sum(c*k*(1j)**(k-1) for k,c in J.items())
    e=round((1j*dJi/Ji).real)
    # V(t)=sum v_j t^j, k=2j+e, v_j=c*(-1)^j ; V(-1)=sum c = p ... compute exactly
    Vm1=0;dV=0
    for k,c in J.items():
        j=(k-e)//2; v=c*(1 if j%2==0 else -1)
        Vm1+=v*(1 if j%2==0 else -1); dV+=v*j*(1 if (j-1)%2==0 else -1)
    return Fraction(-2*p*dV,Vm1)
if __name__=="__main__":
    n=0
    tests=[(p,q) for p in range(3,260,2) for q in range(1,p) if gcd(p,q)==1]
    random.seed(1)
    for _ in range(400):
        p=random.randrange(1001,4001,2);q=random.randrange(1,p)
        if gcd(p,q)==1: tests.append((p,q))
    from collections import Counter
    C=Counter()
    for p,q in tests:
        J=jones(p,q); O=Omega_from_J(J)
        assert O==Omega(p,q),(p,q,O,Omega(p,q))
        assert O.denominator==1
        qb=pow(q,-1,p)
        C[((O-(q+qb))%p==0, (O+(q+qb))%p==0)]+=1
        n+=1
    print("identity OK on",n,"knots",C)
