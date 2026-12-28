from lib import Spoly
from fractions import Fraction
from math import gcd
def frac(cf):
    x=Fraction(0)
    for a in reversed(cf): x=1/(a+x)
    return x
def S(cf):
    x=frac(cf); return Spoly(x.numerator,x.denominator), x
for x in range(2,14):
  for y in range(1,12):
    for z in range(1,12):
     for w in range(1,14):
      ok=True; info=[]
      for t in (1,2):
        su,fu=S([x,y,t,1,z,1,w]); sv,fv=S([y,1,w,t,1,x-1,y])
        if fu.denominator!=fv.denominator or su!=sv: ok=False;break
        info.append(fu.denominator)
      if ok:
        a=frac([x,y,1,1,z,1,w]); b=frac([y,1,w,1,1,x-1,y]); s=a.denominator
        print(x,y,z,w,"s(t)=",info,"delta",info[1]-info[0], "triv" if ((a.numerator-b.numerator)%s==0 or (a.numerator*b.numerator+1)%s==0) else "")
