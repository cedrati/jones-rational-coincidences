import sympy as sp
from math import gcd
exec(open('conj12.py').read().split("# the published")[0])
u=sp.symbols('u');q=sp.symbols('q')
Ss=sp.Matrix([[0,-1],[1,0]]);Tt=sp.Matrix([[u,1],[0,1/u]])
def word(p,a):           # integer matrix with first column (a,p): x = T^k0 S T^k1 S ... (Euclid), and rep
    A,B,C,D=a,(a*pow(a,-1,p)-1)//p if False else None,p,None
    d=pow(a,-1,p);x=(a,(a*d-1)//p,p,d)
    a_,b_,c_,d_=x;w=[]
    while c_:k=a_//c_;w.append(k);a_,b_=a_-k*c_,b_-k*d_;a_,b_,c_,d_=c_,d_,-a_,-b_
    s=a_;last=a_*b_;M=sp.eye(2)
    for k in w:M=M*Tt**k*Ss
    M=s*M*Tt**last
    return [sp.simplify(e) for e in M]
def norm(f):      # Laurent poly in u -> (coeff list) up to unit +-u^k
    f=sp.expand(sp.cancel(f));P=sp.Poly(sp.expand(f*u**200),u);c=P.all_coeffs()[::-1]
    while c and c[0]==0:c=c[1:]
    while c and c[-1]==0:c=c[:-1]
    if c and c[-1]<0:c=[-v for v in c]
    return c
for p,a in((7,2),(7,3),(11,3),(13,5),(24,5)):
    M=word(p,a);S=RS(a+p,p)[1];Sq=[int(v) for v in S]
    # candidates: lower-left entry M[2], others ; compare with S(q) at q=u^2 or u^-2
    sq=sum(c*u**(2*i) for i,c in enumerate(Sq))
    print(p,a,'S=',Sq,' entries:',[norm(e) for e in M],' S(u^2):',norm(sq))
