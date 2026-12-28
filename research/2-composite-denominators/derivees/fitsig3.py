from rho import *
from fitlib import exact_fit
rows=[];ys=[]
mons=[(i,j,k) for i in range(5) for j in range(5) for k in range(-2,5) if i+j<=4 and i+j+k<=4]
names=['c^%d (s13x-s13y)'%k for k in range(0,4)]+['c^%d (s13x+s13y)'%k for k in range(0,4)]+['(x-y) c^%d s22'%k for k in range(0,3)]+['x^%d y^%d c^%d'%m for m in mons]
for c in range(2,64):
  for x in range(1,c):
    if gcd(x,c)==1:
      y=inv(x,c); p=Spoly(x,c); N=len(p)-1
      a13,b13,t22=s13(x,c),s13(y,c),s22(x,c)
      rows.append([F(c)**k*(a13-b13) for k in range(4)]+[F(c)**k*(a13+b13) for k in range(4)]+[(x-y)*F(c)**k*t22 for k in range(3)]+[F(x)**i*F(y)**j*F(c)**k for i,j,k in mons])
      ys.append(F(sum(cf*(2*j-N)**3 for j,cf in enumerate(p))))
print(len(rows),len(names),exact_fit(rows,ys,names))
