from ql import *
from math import gcd
cnt={}
def eqn(p,q): return norm(p)==norm(q)
for s in range(3,80):
    for a in range(1,s):
        if gcd(a,s)!=1: continue
        ai=pow(a,-1,s)
        _,_,Sa,_,Ja=entries(a,s)
        _,_,Sm,_,Jm=entries(-a,s)
        _,_,Si,_,Ji=entries(ai,s)
        _,_,Smi,_,Jmi=entries(-ai,s)
        r=( eqn(Smi,Sa), eqn(Sm,prime(Sa)), eqn(Si,prime(Sa)), eqn(Ji,Ja), eqn(Jm,prime(Ja)), eqn(Jmi,prime(Ja)))
        cnt[r]=cnt.get(r,0)+1
print('(S_{-1/a}=S_a, S_{-a}=S_a\', S_{1/a}=S_a\', J_{1/a}=J_a, J_{-a}=J_a\', J_{-1/a}=J_a\') :',cnt)
