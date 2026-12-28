from rho import *
from fitlib import exact_fit
def s31(h,k): return s13(inv(h,k) if k>1 else 0,k)
mons=[(i,k) for i in range(7) for k in range(7) if i+k<=6]
rows=[];ys=[]
sums=['s13','s31','s22','s11']; scal=[(e,f) for e in range(-3,4) for f in range(-3,4) if -2<=e+f<=2]
names=['c^%d x^%d %s(x,c)'%(e,f,n) for n in sums for (e,f) in scal]+['x^%d c^%d/(x^3 c^3)'%m for m in mons]
for c in range(2,60):
  for x in range(2,c):
    if gcd(x,c)==1:
      sv=[s13(x,c),s31(x,c),s22(x,c),ded(x,c)]
      rows.append([F(c)**e*F(x)**f*v for v in sv for (e,f) in scal]+[F(x**i*c**k,x**3*c**3) for i,k in mons])
      ys.append(s31(c,x))
print(len(rows),len(names))
print('s31(c,x):',exact_fit(rows,ys,names))
