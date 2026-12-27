"""Exact checks of steps 1, 2 and 4 of PROOF.md. Needs sympy."""
from math import gcd
from laurent import *
p,q1,q2=943,173,196
print("1. Jones equal:",lp(J(p,q1))==lp(J(p,q2)),"; class:",[q for q in range(1,p) if gcd(p,q)==1 and ky(J(p,q))==ky(J(p,q1))])
print("   inverses:",pow(q1,-1,p),pow(q2,-1,p),"; Jones not palindromic:",lp(J(p,q1))!=star(lp(J(p,q1))))
a1,a2=lp(alpha(p,q1)),lp(alpha(p,q2));f1,f2=a1.factor_list(),a2.factor_list()
x=sp.symbols('x');half=lambda P:sp.Poly({(k[0]//2,):v for k,v in P.terms()},x)
assert all(k[0]%2==0 for P in(a1,a2) for k in P.monoms())
F1,F2=half(a1).factor_list()[1],half(a2).factor_list()[1]
print("2. alpha1 =",[(f.as_expr(),e,f.eval(1)) for f,e in F1]);print("   alpha2 =",[(f.as_expr(),e,f.eval(1)) for f,e in F2])
st=lambda P:(lambda c:sp.Poly(c if c[0]>0 else [-t for t in c],x))(P.all_coeffs()[::-1])
r=[f for f,e in F1 if abs(f.eval(1))==23][0];s=[f for f,e in F1 if abs(f.eval(1))==41][0]
print("   r,s not self-reciprocal:",r!=st(r),s!=st(s),"; r,r*,s,s* different:",len({tuple(g.all_coeffs()) for g in(r,st(r),s,st(s))})==4)
G={tuple(f.all_coeffs()) for f,e in F2};print("   alpha2 is r s* or r* s:",G in({tuple(r.all_coeffs()),tuple(st(s).all_coeffs())},{tuple(st(r).all_coeffs()),tuple(s.all_coeffs())}))
print("   exponents 1:",all(e==1 for _,e in F1+F2))
bad=[]
for l,f in((23,r),(41,s)):
    for q in range(1,l):
        j=lp(J(l,q))
        if all(k[0]%2==0 for k in j.monoms()) and tuple(half(j).all_coeffs()) in {tuple(f.all_coeffs()),tuple(st(f).all_coeffs())}:bad.append((l,q))
print("3. rational knots with bracket equal to r, r*, s or s*:",bad)
# 4. algebra of Template II: Q=E W E, Q*=Q^-1; four kinds of blocks; same D for all
a,b,c,w,z=sp.symbols('a b c w z');d=(1+b*c)/a
Q=sp.Matrix([[a,b],[c,d]]);rev=lambda M:sp.Matrix([[M[0,0],M[1,0]/w],[M[0,1]*w,M[1,1]]])
Z=sp.diag(z,1/z);D=sp.diag(1,-d/a)# D^-1 U D : (12) times -d/a
ok=[];div=[]
for e in(0,1):
    for f in(0,1):
        A=lambda M:rev(M) if e else M
        Bq=lambda M:M.inv() if f else rev(M).inv()
        U=A(Q)*Z*Bq(Q);V=A(Q.inv())*Z*Bq(Q.inv())
        ok.append(all(sp.simplify(t)==0 for t in V-D.inv()*U*D));div.append(sp.simplify(U[0,1]/a).subs(a,0) not in(sp.zoo,sp.nan))
print("4. Template II blocks: V = D^-1 U D for the four kinds:",ok,"; upper right entry divisible by a:",div)
