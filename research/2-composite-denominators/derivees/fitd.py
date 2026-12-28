from rho import *
from fit2 import s13, ded
import sympy as sp, itertools
def mat(G,k): return sp.Matrix(2,2,lambda i,j: hder(G[i][j],k))
Ssp=sp.Matrix([[0,-1],[1,0]])
mons=[(i,j,k) for i in range(4) for j in range(4) for k in range(4) if i+j+k in (1,3)]
names=['x^%d y^%d c^%d /c'%m for m in mons]+['c*s13(x)','c*s13(y)','x*ded','y*ded','c*ded']
rows=[];targets=[]
for s in range(3,45):
  for a in range(1,s):
    if gcd(a,s)==1:
      G=gamma_rho(a,s); r0,r1,r2=mat(G,0),mat(G,1),mat(G,2)
      psi2=r2+2*(Ssp*r1-r1*Ssp)+(Ssp*Ssp*r0-2*Ssp*r0*Ssp+r0*Ssp*Ssp)
      d=psi2*r0.inv()
      x,y,c=a,inv(a,s),s
      v=[sp.Rational(x**i*y**j*c**k,c) for (i,j,k) in mons]
      D=ded(a,s); v+= [sp.Rational(str(c*s13(x,c))),sp.Rational(str(c*s13(y,c))),sp.Rational(str(x*D)),sp.Rational(str(y*D)),sp.Rational(str(c*D))]
      sig2=r2[1,0]
      rows.append(v);targets.append((d[0,0],d[0,1],d[1,0],sig2))
M=sp.Matrix(rows)
for t in range(4):
  y=sp.Matrix([tt[t] for tt in targets])
  sol=(M.T*M).LUsolve(M.T*y); res=M*sol-y
  print(['d00','d01','d10','sigma2'][t],'resid',max(abs(z) for z in res))
  print({n:v for n,v in zip(names,sol) if v!=0})
