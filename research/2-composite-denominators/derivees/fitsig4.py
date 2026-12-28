from rho import *
from fitlib import exact_fit
from fractions import Fraction as F
import sympy
xs=sympy.symbols('x')
Bp=[sympy.Poly(sympy.bernoulli(k,xs),xs) for k in range(7)]
def Bbar(k,t):
    t=F(t); t=t-(t.numerator//t.denominator)
    if k==1 and t==0: return F(0)
    return sum(F(int(sympy.Rational(c).p),int(sympy.Rational(c).q))*t**e for (e,),c in Bp[k].terms())
cache={}
def spq(p,q,h,k):
    key=(p,q,h%k,k)
    if key not in cache: cache[key]=sum(Bbar(p,F(n,k))*Bbar(q,F(h*n,k)) for n in range(1,k))
    return cache[key]
rows=[];ys=[];names=[]
first=True
for c in range(3,48):
  for x in range(1,c):
    if gcd(x,c)!=1: continue
    y=inv(x,c); t=y-x; p=Spoly(x,c); N=len(p)-1
    sig4=F(sum(cf*(2*j-N)**4 for j,cf in enumerate(p)))
    v=[];nm=[]
    W6={'s15+s51':spq(1,5,x,c)+spq(5,1,x,c),'s33':spq(3,3,x,c),'s24':spq(2,4,x,c)+spq(4,2,x,c)}
    for n_,val in W6.items():
        for k in range(2,5): v.append(F(c)**k*val); nm.append('c^%d %s'%(k,n_))
    S22=spq(2,2,x,c); A3=spq(1,3,x,c)-spq(3,1,x,c)
    for k in range(0,4): v.append(F(c)**k*S22); nm.append('c^%d s22'%k)
    for k in range(-1,3): v.append(F(c)**k*t*t*S22); nm.append('c^%d t^2 s22'%k)
    for k in range(-1,3): v.append(F(c)**k*t*A3); nm.append('c^%d t A3'%k)
    v.append(F(c)**4*S22*S22); nm.append('c^4 s22^2')
    for i in range(0,5,2):
        for k in range(-4,5):
            if i+k<=4: v.append(F(t)**i*F(c)**k); nm.append('t^%d c^%d'%(i,k))
    rows.append(v); ys.append(sig4); names=nm
print(len(rows),len(names)); print(exact_fit(rows,ys,names))
