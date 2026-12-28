from rho import *
import itertools
from sympy import isprime
def sig(a,s):
    p=Spoly(a,s);N=len(p)-1
    return [sum(cf*(2*j-N)**k for j,cf in enumerate(p)) for k in range(5)],N
# test: sigma2 mod s linear in monomials a^i ai^j (i+j<=4) with coefficients in Z/s, for primes s
for s in [p for p in range(11,60) if isprime(p)]:
    import sympy
    mons=[(i,j) for i in range(5) for j in range(5) if i+j<=4]
    rows=[];ys=[]
    for a in range(1,s):
        ai=inv(a,s); rows.append([pow(a,i,s)*pow(ai,j,s)%s for i,j in mons]); ys.append(sig(a,s)[0][2]%s)
    M=sympy.Matrix(rows); y=sympy.Matrix(ys)
    from sympy.polys.matrices import DomainMatrix
    from sympy import GF
    A=DomainMatrix.from_Matrix(M.row_join(y)).convert_to(GF(s))
    B=DomainMatrix.from_Matrix(M).convert_to(GF(s))
    print(s, 'rank M',B.rank(),'rank [M|y]',A.rank())
