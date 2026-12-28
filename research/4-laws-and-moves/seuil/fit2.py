from jl import *
import numpy as np
def trueV(p,q):
    J=jones(p,q)
    # J(u)=±u^e V(-u^2); find e: e = i J'(i)/J(i)
    Ji=sum(c*(1j)**k for k,c in J.items()); dJi=sum(c*k*(1j)**(k-1) for k,c in J.items())
    e=(1j*dJi/Ji); e=round(e.real); assert abs(Ji)>0.5
    V={}
    for k,c in J.items():
        j=(k-e); assert j%2==0; j//=2
        V[j]=c*(1 if j%2==0 else -1)
    s=sum(V.values())
    if s<0: V=neg(V)
    assert sum(V.values())==1 and sum(j*c for j,c in V.items())==0
    return V
rows=[]
for p in range(3,60,2):
    for q in range(1,p):
        if gcd(p,q)!=1: continue
        V=trueV(p,q)
        Vm1=sum(c*(1 if j%2==0 else -1) for j,c in V.items()); dV=sum(c*j*(1 if (j-1)%2==0 else -1) for j,c in V.items())
        r=Fraction(dV,Vm1)
        rows.append((p,q,r,ded(q,p),murasugi_sig(p,q),min(V)+max(V)))
A=np.array([[float(x[3]),x[4],1] for x in rows]);y=np.array([float(x[2]) for x in rows])
sol,res,_,_=np.linalg.lstsq(A,y,rcond=None);print(sol,max(abs(A@sol-y)))
A=np.array([[float(x[3]),x[4],x[5],1] for x in rows])
sol,res,_,_=np.linalg.lstsq(A,y,rcond=None);print(sol,max(abs(A@sol-y)))
print(rows[:8])
