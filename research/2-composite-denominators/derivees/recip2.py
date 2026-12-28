from rho import *
from fitlib import exact_fit
def s31(h,k): return s13(inv(h,k) if k>1 else 0,k)
mons=[(i,k) for i in range(6) for k in range(6) if i+k<=4]
rows=[];ys=[];names=["c2/x2 s13(x,c)","c2/x2 s31(x,c)"]+['x^%d c^%d/(xc)'%m for m in mons]
for c in range(2,40):
  for x in range(1,c):
    if gcd(x,c)==1:
      rows.append([F(c*c,x*x)*s13(x,c),F(c*c,x*x)*s31(x,c)]+[F(x**i*c**k,x**3*c) for i,k in mons])
      ys.append(s31(c,x) if x>1 else F(0))
print('s31(c,x):',exact_fit(rows,ys,names))
ys=[s13(c%x,x) if x>1 else F(0) for c in range(2,40) for x in range(1,c) if gcd(x,c)==1]
print('s13(c,x):',exact_fit(rows,ys,names))
