import random
from lib import *
from fractions import Fraction
def cf2frac(cf):
    x=Fraction(0)
    for a in reversed(cf): x=1/(a+x)
    return x
def frac2cf(x):
    a,s=x.numerator,x.denominator; return rcf(a,s)
def c(X):  # complement 1-[0;X]
    return frac2cf(1-cf2frac(X))
random.seed(1)
from collections import Counter
st=Counter()
for it in range(3000):
    A=[random.randint(1,4) for _ in range(random.randint(1,3))]
    B=[random.randint(1,4) for _ in range(random.randint(1,3))]
    m=random.randint(1,4)
    u=A+[m]+B; v=c(B)+[m]+c(A)
    x=cf2frac(u); y=cf2frac(v)
    if x.denominator!=y.denominator: st['diffden']+=1; continue
    s=x.denominator; a=x.numerator; b=y.numerator
    triv = (a-b)%s==0 or (a*b+1)%s==0
    eq = Spoly(a,s)==Spoly(b,s) or Spoly(a,s)==rev(Spoly(b,s))
    st[(eq,triv)]+=1
print(st)
