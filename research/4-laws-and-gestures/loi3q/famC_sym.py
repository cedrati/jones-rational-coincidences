import sympy as sp
from symlib import q,S_cf
from lib import Spoly
from fractions import Fraction
Y,T=sp.symbols('Y T',positive=True)
def num(cf):
    x=Fraction(0)
    for a in reversed(cf): x=1/(a+x)
    return Spoly(x.numerator,x.denominator)
for test in ([4,2,3,1,2],[5,2,1,1,1,1,3],[2,1,3,4],[4,1,2,1,3,2]):
    e=S_cf([q**a for a in test]); pn=num(test)
    assert sp.expand(e-sum(int(c)*q**i for i,c in enumerate(pn.coeffs())))==0
print("sanity ok (odd and even lengths)")
L=S_cf([Y*q**3,Y,T,q,Y/q,q,Y*q]); R=S_cf([Y,q,Y*q,T,q,Y*q**2,Y])
print("family C identity:", sp.simplify(L-R)==0)
L=S_cf([q**4,q,q**2,T,q**3,q**2]); R=S_cf([q**3,q**2,T,q**4,q,q**2])
print("family 7 (coordinator) identity:", sp.simplify(L-R)==0)
