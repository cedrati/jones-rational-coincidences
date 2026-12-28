# Exact Laurent polynomials in u: dict exp->coeff.  Model 1 (triangular) and model 2 (T-eigenbasis).
from math import gcd
def lmul(p,r):
    o={}
    for i,x in p.items():
        for j,y in r.items(): o[i+j]=o.get(i+j,0)+x*y
    return {k:v for k,v in o.items() if v}
def ladd(p,r,c=1):
    o=dict(p)
    for k,v in r.items(): o[k]=o.get(k,0)+c*v
    return {k:v for k,v in o.items() if v}
def mm(X,Y): return [[ladd(lmul(X[i][0],Y[0][j]),lmul(X[i][1],Y[1][j])) for j in range(2)] for i in range(2)]
def h(k):  # (u^k-u^-k)/(u-u^-1)
    if k>=0: return {k-1-2*j:1 for j in range(k)}
    return {e:-c for e,c in h(-k).items()}
def rT(k): return [[{k:1},h(k)],[{},{-k:1}]]
rS=[[{},{0:-1}],[{0:1},{}]]
I2=[[{0:1},{}],[{},{0:1}]]
def word(g):
    """decompose integer matrix g in SL2(Z) as list of ('T',k)/('S',) with g = prod; via Euclid on first column"""
    (a,b),(c,d)=g; w=[]
    while c!=0:
        k=a//c  # floor
        w.append(('T',k)); a,b=a-k*c,b-k*d
        # now g1=(a,b;c,d) = S * g2, g2=S^{-1}g1=(c,d;-a,-b)
        w.append(('S',)); a,b,c,d=c,d,-a,-b
    # g = +-T^b with a=d=+-1
    w.append(('E',a,b))
    return w
def rho1(g):
    M=I2
    for x in word(g):
        if x[0]=='T': M=mm(M,rT(x[1]))
        elif x[0]=='S': M=mm(M,rS)
        else:
            sg,b=x[1],x[2]   # remaining matrix (sg, b; 0, sg) = sg*T^(sg*b)
            M=mm(M,rT(sg*b))
            if sg==-1: M=[[{e:-v for e,v in z.items()} for z in r] for r in M]
    return M
def ev(p,x=1): return sum(v*x**e for e,v in p.items())
def prime(p): return {-e:v for e,v in p.items()}
delta={1:1,-1:-1}; Nn={2:1,0:-1,-2:1}
def norm(p):
    """normalise up to +-u^k: min exponent 0, first coeff >0; returns tuple"""
    if not p: return ()
    m=min(p); M=max(p); sg=1 if p[m]>0 else -1
    return tuple(sg*p.get(m+i,0) for i in range(M-m+1))
def gam(a,s):
    a%=s; ai=pow(a,-1,s); b=(a*ai-1)//s
    return ((a,b),(s,ai))
def entries(a,s):
    M=rho1(gam(a,s)); A,B=M[0]; C,D=M[1]
    J=ladd(C,lmul(delta,D),-1)
    return A,B,C,D,J
