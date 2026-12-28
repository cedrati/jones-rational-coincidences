from jl import *
import itertools, numpy as np
rows=[]
for p in range(3,80,2):
    for q in range(1,p):
        if gcd(p,q)!=1: continue
        J=jones(p,q);W,span=slope(J)
        qs=pow(q,-1,p)
        D=ded(q,p)*12*p   # integer? 
        sig=murasugi_sig(p,q)
        c=sum(cf(p,q))
        rows.append((p,q,W,span,D,sig,qs,c))
print(rows[:10])
# fit W = a*D + b*p*sig + e*p*... 
A=np.array([[float(r[4]),r[0]*r[5],r[0]] for r in rows]);y=np.array([r[2] for r in rows],float)
sol,res,_,_=np.linalg.lstsq(A,y,rcond=None);print(sol,res)
print(max(abs(A@sol-y)))
