from base import *
import sympy as sp
def B(k,x):
    x=F(x); x=x-(x.numerator//x.denominator)
    if k==1: return F(0) if x==0 else x-F(1,2)
    if k==2: return x*x-x+F(1,6)
    if k==3: return x**3-F(3,2)*x**2+F(1,2)*x
def s13(a,c): return sum(B(1,F(n,c))*B(3,F(a*n,c)) for n in range(1,c))
def s22(a,c): return sum(B(2,F(n,c))*B(2,F(a*n,c)) for n in range(1,c))
rows=[];rhs=[]
names=['s3','s','1/s','(a2+ai2)/s','a*ai/s','s*ded','s*s13a+s13ai','s*s22','a+ai','s2']
import random
data=[]
for s in range(3,60):
  for a in range(1,s):
    if gcd(a,s)==1:
      p=Spoly(a,s);N=len(p)-1;ai=inv(a,s)
      sig2=sum(c*(2*j-N)**2 for j,c in enumerate(p))
      assert sum(c*(2*j-N) for j,c in enumerate(p))==ai-a
      v=[F(s**3),F(s),F(1,s),F(a*a+ai*ai,s),F(a*ai,s),s*ded(a,s),s*(s13(a,s)+s13(ai,s)),s*s22(a,s),F(a+ai),F(s*s)]
      data.append((v,F(sig2)))
M=sp.Matrix([[sp.Rational(x.numerator,x.denominator) for x in v] for v,_ in data])
y=sp.Matrix([sp.Rational(t.numerator,t.denominator) for _,t in data])
sol=(M.T*M).LUsolve(M.T*y)
print(dict(zip(names,sol)))
r=M*sol-y; print('max resid',max(abs(x) for x in r))
