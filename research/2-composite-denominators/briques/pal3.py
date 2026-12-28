from lib import *
from fractions import Fraction
from collections import defaultdict
def frac_from_rcf(cf):  # [0;cf]
    x=Fraction(0)
    for a in reversed(cf): x=1/(a+x) if x or True else 0
    return x
def S_of_cf(cf):
    x=Fraction(0)
    for a in reversed(cf): x=1/(a+x)
    return Spoly(x.numerator,x.denominator), x
G=defaultdict(list)
for n in range(1,40):
    for m in range(1,80):
        x=Fraction(0)
        for a in reversed([n,m,n]): x=1/(a+x)
        s=x.denominator
        if s>3000: continue
        G[(s,str(Spoly(x.numerator,s)))].append((n,m))
for k,v in sorted(G.items()):
    if len(v)>1: print(k[0],v)
