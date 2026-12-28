from rho import *
from fitlib import exact_fit
import sympy as sp
def mat(G,k): return sp.Matrix(2,2,lambda i,j: hder(G[i][j],k))
Ssp=sp.Matrix([[0,-1],[1,0]])
mons=[(i,j,k) for i in range(4) for j in range(4) for k in range(4) if i+j+k in (1,3)]+[(i,j,k) for i in range(3) for j in range(3) for k in range(3) if i+j+k in (0,2)]
names=['x^%d y^%d c^%d'%m+('/c' if sum(m)%2 else '') for m in mons]+['c2*s13(x)','c2*s13(y)','c2*s22','c*x*ded','c*y*ded','c2*ded','ded']+[p+q for p in ['cx*','cy*','x2*','y2*','xy*'] for q in ['s13x','s13y','s22']]
rows=[];T=[]
for s in range(3,56):
  for a in range(1,s):
    if gcd(a,s)==1:
      G=gamma_rho(a,s); r0,r1,r2=mat(G,0),mat(G,1),mat(G,2)
      psi2=r2+2*(Ssp*r1-r1*Ssp)+(Ssp*Ssp*r0-2*Ssp*r0*Ssp+r0*Ssp*Ssp)
      d=psi2*r0.inv()
      x,y,c=a,inv(a,s),s
      v=[F(x**i*y**j*c**k, c if (i+j+k)%2 else 1) for (i,j,k) in mons]
      D=ded(a,s);S1,S2,S3=s13(x,c),s13(y,c),s22(x,c)
      v+=[c*c*S1,c*c*S2,c*c*S3,c*x*D,c*y*D,c*c*D,D]+[p*qq for p in [c*x,c*y,x*x,y*y,x*y] for qq in [S1,S2,S3]]
      rows.append(v);T.append([F(str(d[0,0])),F(str(d[0,1])),F(str(d[1,0])),F(str(r2[1,0]))])
for t in range(4):
  print(['d00','d01','d10','sigma2'][t], exact_fit(rows,[tt[t] for tt in T],names))
