from rho import *
from fitlib import exact_fit
mons=[(i,j,k) for i in range(4) for j in range(4) for k in range(5) if i+j+k<=4]
names=['c2*s22']+['x^%d y^%d c^%d /c'%m for m in mons]
rows=[];ys=[]
for c in range(2,60):
  for x in range(1,c):
    if gcd(x,c)==1:
      y=inv(x,c); p=Spoly(x,c); N=len(p)-1
      rows.append([c*c*s22(x,c)]+[F(x**i*y**j*c**k,c) for i,j,k in mons])
      ys.append(F(sum(cf*(2*j-N)**2 for j,cf in enumerate(p))))
print(len(rows),len(names),exact_fit(rows,ys,names))
