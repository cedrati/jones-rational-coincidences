from rho import *
pass
import sympy as sp
def mat(G,k): return sp.Matrix(2,2,lambda i,j: hder(G[i][j],k))
Ssp=sp.Matrix([[0,-1],[1,0]])
mons=[(i,j,k) for i in range(4) for j in range(4) for k in range(4) if i+j+k in (1,3)]+[(i,j,k) for i in range(3) for j in range(3) for k in range(3) if i+j+k in (0,2)]
names=['x^%d y^%d c^%d'%m+('/c' if sum(m)%2 else '') for m in mons]+['c2*s13(x)','c2*s13(y)','c2*s22','c*x*ded','c*y*ded','c2*ded','ded']+[p+q for p in ['cx*','cy*','x2*','y2*','xy*'] for q in ['s13x','s13y','s22']]
rows=[];targets=[]
for s in range(3,56):
  for a in range(1,s):
    if gcd(a,s)==1:
      G=gamma_rho(a,s); r0,r1,r2=mat(G,0),mat(G,1),mat(G,2)
      psi2=r2+2*(Ssp*r1-r1*Ssp)+(Ssp*Ssp*r0-2*Ssp*r0*Ssp+r0*Ssp*Ssp)
      d=psi2*r0.inv()
      x,y,c=a,inv(a,s),s
      v=[sp.Rational(x**i*y**j*c**k, c if (i+j+k)%2 else 1) for (i,j,k) in mons]
      D=sp.Rational(str(ded(a,s)))
      S1,S2,S3=sp.Rational(str(s13(x,c))),sp.Rational(str(s13(y,c))),sp.Rational(str(s22(x,c)))
      v+=[c*c*S1,c*c*S2,c*c*S3,c*x*D,c*y*D,c*c*D,D]+[p*q for p in [c*x,c*y,x*x,y*y,x*y] for q in [S1,S2,S3]]
      rows.append(v);targets.append((d[0,0],d[0,1],d[1,0],r2[1,0]))
M=sp.Matrix(rows)
print(M.shape, M.rank())
for t in range(4):
  y=sp.Matrix([tt[t] for tt in targets])
  A=M.row_join(y); ok=A.rank()==M.rank()
  print(['d00','d01','d10','sigma2'][t],'exact fit:',ok)
  if ok:
    sol,par=M.gauss_jordan_solve(y); sol=sol.subs({p:0 for p in par})
    print({n:v for n,v in zip(names,sol) if v!=0})
