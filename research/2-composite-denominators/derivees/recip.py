from rho import *
from fitlib import exact_fit
mons=[(i,j,k) for i in range(6) for j in range(6) for k in range(6) if i+j+k<=5]
rows=[];ys=[];names=['c2*s13(x,c)','x2c2*s13(y,c)','c2 s22(x,c)']+['x^%d y^%d c^%d/(xc)'%m for m in mons]
for c in range(3,45):
  for x in range(1,c):
    if gcd(x,c)==1 and x>1:
      y=inv(x,c); b=(x*y-1)//c
      rows.append([c*c*s13(x,c),x*x*c*c*s13(y,c),c*c*s22(x,c)]+[F(x**i*y**j*c**k,x*c) for i,j,k in mons])
      ys.append(x*x*c*c*s13(b,x))
ok,sol=exact_fit(rows,ys,names); print(ok,sol)
