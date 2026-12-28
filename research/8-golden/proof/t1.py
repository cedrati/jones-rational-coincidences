from lib import *
from conj12 import RS
import random
# check decomposition
for s in range(2,60):
    for a in range(1,s):
        if gcd(a,s)==1: assert wordmat(decomp(gam(a,s)))==gam(a,s)
# Sigma vs RS
for s in range(2,80):
    for a in range(1,s):
        if gcd(a,s)==1:
            S=RS(a+s,s)[1]; P={2*i:c for i,c in enumerate(S) if c}
            assert unit(Sig(a,s),P), (a,s)
print('D1 ok')
# known Jones (t=-u^2) : figure-eight s=5; 5_2: s=7; 6_1: s=9; trefoil s=3
for s in (3,5,7,9):
    for a in range(1,s):
        if gcd(a,s)==1: print(s,a,norm(Jon(a,s)))
