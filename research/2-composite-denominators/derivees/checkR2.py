from rho import *
from sig2formula import f10
def s31(h,k): return s13(inv(h,k) if k>1 else 0,k)
bad=0;n=0
import random
random.seed(1)
for c in list(range(2,80))+random.sample(range(80,400),25):
  for x in range(1,c):
    if gcd(x,c)!=1: continue
    if c>80 and random.random()>0.15: continue
    n+=1
    # Apostol reciprocity (R1): x^2 s13(c,x)+c^2 s13(x,c) = (5x^2c^2-x^4-c^4-3)/(120xc)
    if x>=1 and x*x*(s13(c%x,x) if x>1 else 0)+c*c*s13(x,c)!=F(5*x*x*c*c-x**4-c**4-3,120*x*c): bad+=1;print('R1',c,x)
    lhs=s31(c%x,x) if x>1 else F(0)
    rhs=-s31(x,c)-s13(x,c)/x**2+F(3,2*x)*s22(x,c)+(F(-1,120)-F(c**4,40)+F(x*x*c**3,24)-F(x**4,120))/(x**3*c**3)
    if lhs!=rhs: bad+=1; print('R2',c,x)
print(n,'pairs; failures',bad)
