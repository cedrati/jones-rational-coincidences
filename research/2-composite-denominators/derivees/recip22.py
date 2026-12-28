from rho import *
from fitlib import exact_fit
mons=[(i,k) for i in range(6) for k in range(6) if i+k<=4]
names=['C^%d D^%d/(CD)'%m for m in mons]
rows=[];ys=[]
for C in range(2,50):
  for D in range(1,C):
    if gcd(C,D)==1:
      rows.append([F(C**i*D**k,C*D) for i,k in mons]); ys.append(C*C*s22(D,C)+D*D*s22(C,D))
print(exact_fit(rows,ys,names))
