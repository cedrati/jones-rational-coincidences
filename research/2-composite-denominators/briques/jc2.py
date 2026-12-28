from lib import *
from flint import fmpz_poly
q=fmpz_poly([0,1]); one=fmpz_poly([1])
def norm(p):
    c=list(p.coeffs())
    while c and c[0]==0: c=c[1:]
    if c and c[-1]<0: c=[-x for x in c]
    return tuple(c)
def RS(r,s):
    cs=[]
    while s:
        k=-(-r//s); cs.append(k); r,s=s,k*s-r
    M=mat(cs); return M
ok=bad=0
for s in range(2,151):
    for a in range(1,s):
        if gcd(a,s)!=1: continue
        M=RS(a+s,s); R,S,D=M[0][0],M[1][0],M[1][1]
        Jc=(q-one)*R+S; Jr=S+(one-q)*D
        Mk=RS(s,a) if a>1 else None
        if a==1: continue
        Jk=q*Mk[0][0]+(one-q)*Mk[1][0]   # KMRWY J_{s/a}
        c1 = norm(Jc) in (norm(Jk),norm(rev(Jk)))
        # Jr vs J of s/a^{-1}
        ai=inv(a,s)
        if ai==1: continue
        Mi=RS(s,ai); Ji=q*Mi[0][0]+(one-q)*Mi[1][0]
        c2 = norm(Jr) in (norm(Jk),norm(rev(Jk)),norm(Ji),norm(rev(Ji)))
        if c1 and c2: ok+=1
        else:
            bad+=1
            if bad<5: print("bad",s,a,c1,c2)
print("ok",ok,"bad",bad)
