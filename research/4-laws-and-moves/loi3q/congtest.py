# test whether rho_u mod (Phi_n(u), M) kills random elements of Gamma(L)
import sys, random
from math import gcd
n=int(sys.argv[1]); M=int(sys.argv[2]); L=int(sys.argv[3]); trials=int(sys.argv[4])
from sympy import cyclotomic_poly, Symbol, Poly
x=Symbol('x'); PH=[int(c) for c in Poly(cyclotomic_poly(n,x),x).all_coeffs()][::-1]  # low->high, monic
d=len(PH)-1
def pmul(A,B):
    r=[0]*(2*d)
    for i,a in enumerate(A):
        if a:
            for j,b in enumerate(B): r[i+j]+=a*b
    for k in range(2*d-1,d-1,-1):
        c=r[k]
        if c:
            for i in range(d+1): r[k-d+i]-=c*PH[i]
    return [v%M for v in r[:d]]
def padd(A,B): return [(a+b)%M for a,b in zip(A,B)]
def mm(X,Y): return [[padd(pmul(X[i][0],Y[0][j]),pmul(X[i][1],Y[1][j])) for j in range(2)] for i in range(2)]
one=[1]+[0]*(d-1); zero=[0]*d
u=[0,1]+[0]*(d-2)
# u^{-1}: u^n=1 so u^{-1}=u^{n-1}
def upow(e):
    e%=n; r=one
    for _ in range(e): r=pmul(r,u)
    return r
I=[[one,zero],[zero,one]]
Tm=[[u,one],[zero,upow(-1)]]
# T^{-1} = [[u^-1, -1],[0,u]]
Ti=[[upow(-1),[(-v)%M for v in one]],[zero,u]]
Sm=[[zero,[(-v)%M for v in one]],[one,zero]]
Si=[[zero,one],[[(-v)%M for v in one],zero]]
def Tpow(k):
    R=I; B=Tm if k>0 else Ti
    for _ in range(abs(k)): R=mm(R,B)
    return R
def rho(g):
    a,b,c,dd=g; R=I
    # reduce: gamma = T^k S gamma'
    while c!=0:
        k=-(-a//c) if c>0 else a//c   # any k works
        k=round(a/c)
        # T^{-k} gamma
        a,b=a-k*c,b-k*dd
        R=mm(R,Tpow(k))
        # S^{-1} (a b; c d) = (0 1;-1 0)(a b;c d) = (c d; -a -b)
        a,b,c,dd=c,dd,-a,-b
        R=mm(R,Sm)
    # now gamma = ±T^b
    if a==1: R=mm(R,Tpow(b))
    else:
        R=mm(R,mm(Sm,Sm)); R=mm(R,Tpow(-b))
    return R
def randgam(L):
    while True:
        c=L*random.randint(1,10**6)*random.choice([1,-1]); a=1+L*random.randint(-10**6,10**6)
        if gcd(a,c)!=1: continue
        dd=pow(a,-1,abs(c))
        # adjust d by kc so that b=(ad-1)/c ≡0 mod L
        for k in range(L):
            d2=dd+k*abs(c); b=(a*d2-1)//c
            if (a*d2-1)%c==0 and b%L==0: return (a,b,c,d2)
# sanity: rho(T) and rho(S)
assert rho((1,1,0,1))==Tm
bad=0
for t in range(trials):
    g=randgam(L); R=rho(g)
    if R!=I and R!=mm(Sm,Sm): bad+=1
print("n",n,"M",M,"L",L,"nontrivial images:",bad,"/",trials)
