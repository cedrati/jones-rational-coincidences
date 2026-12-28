from omega import *
from collections import Counter
import numpy as np
rows=[]
for p in range(3,150,2):
    for q in range(1,p):
        if gcd(p,q)!=1: continue
        J=jones(p,q)
        Ji=sum(c*(1j)**k for k,c in J.items()); dJi=sum(c*k*(1j)**(k-1) for k,c in J.items())
        e=round((1j*dJi/Ji).real)
        mn=(min(J)-e)//2; mx=(max(J)-e)//2
        a=cf(q,p)[1:]
        rows.append((p,q,mn+mx,mx-mn,sigma(p,q),sum(a),sum(v*(-1)**i for i,v in enumerate(a)),len(a)%2))
A=np.array([[r[4],r[6],r[7],1] for r in rows],float);y=np.array([r[2] for r in rows],float)
sol=np.linalg.lstsq(A,y,rcond=None)[0];print(sol,max(abs(A@sol-y)))
print(Counter((r[3]-r[5]) for r in rows))
print(rows[:12])
