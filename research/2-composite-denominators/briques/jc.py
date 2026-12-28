from lib import *
from flint import fmpz_poly
q=fmpz_poly([0,1]); one=fmpz_poly([1])
def norm(p):
    c=p.coeffs()
    while c and c[0]==0: c=c[1:]
    if c and c[-1]<0: c=[-x for x in c]
    return tuple(c)
def RS(r,s): # R,S of r/s (r/s>1) via negative CF
    cs=[]; 
    while s:
        k=-(-r//s); cs.append(k); r,s=s,k*s-r
    M=mat(cs); return M[0][0],M[1][0],M
def Jkm(r,s):
    R,S,_=RS(r,s); return q*R+(one-q)*S
for s in [7,9,11,15,24]:
    for a in range(1,s):
        if gcd(a,s)!=1: continue
        R,S,M=RS(a+s,s)
        Jc=(q-one)*R+S; Jr=S+(one-q)*M[1][1]
        targets={}
        for b in range(1,s):
            if gcd(b,s)!=1: continue
            # knot s/b, alpha=s/b>1
            J=Jkm(s,b); targets.setdefault(norm(J),[]).append(b); targets.setdefault(norm(rev(J)),[]).append(-b)
        print(s,a,"Jc~",targets.get(norm(Jc)),"Jr~",targets.get(norm(Jr)),"Jc(-q)?",targets.get(norm(Jc(fmpz_poly([0,-1])))))
