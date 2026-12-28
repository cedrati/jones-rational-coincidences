"""Check d = (1+sigma_*)[g] with sigma = eps*U_t (an anti-holomorphic involution normalizing Gamma_t),
transport sigma to Gamma0(b^2) and compare it with eps*W_N modulo Gamma0(N). usage: python3 sigma.py b"""
import sys,pickle,random
from fractions import Fraction as Fr
from math import gcd
from lib import *
b=int(sys.argv[1]);N=b*b;M=X0(N)
def conjQ(x,s):
    a,b_,c,d=s;det=a*d-b_*c;y=mul(mul(s,x),(d,-b_,-c,a))
    return tuple(Fr(e,det) for e in y)
def gam(n):
    # gamma=(-v,u;-b,-n), b*u+n*v=1 ; gamma^{-1} Gamma0(N) gamma = Gamma_t
    def eg(a,c):
        if c==0:return (1,0,a)
        x,y,g=eg(c,a%c);return (y,x-(a//c)*y,g)
    u,v,g=eg(b,n);assert g==1 and b*u+n*v==1;return (-v,u,-b,-n)
L=pickle.load(open(f'd_{b}.pkl','rb'))
bad=0;checked=0;types={}
eW=(0,-1,-N,0)
for x in random.Random(1).sample(L,min(300,len(L))):
    n=x['n'];gm=gam(n);gi=inv(gm)
    g=x['g'];gp=mul(mul(gm,g),gi);assert gp[2]%N==0
    s=mul(mul(gm,(b,n,0,-b)),gi)              # b*sigma transported (integer matrix, det -b^2)
    # sigma' g' sigma'^-1 must be in Gamma0(N)
    y=conjQ(gp,s);assert all(e.denominator==1 for e in y) and y[2]%N==0
    y=tuple(int(e) for e in y)
    cg=M.cls(gp);cy=M.cls(y)
    d=[a+c for a,c in zip(cg,cy)]               # (1+sigma)[g]
    checked+=1
    if d!=x['d']:bad+=1
    # compare s with eps*W: s * (eW)^{-1} should be scalar * Gamma0(N)
    z=mul(s,(0,-1,-N,0));  # eW^{-1} = eW/(-N) up to sign: eW*eW = (N,0,0,N)
    gg=0
    for e in z:gg=gcd(gg,e)
    z=tuple(e//gg for e in z);det=z[0]*z[3]-z[1]*z[2]
    types[(det,z[2]%N==0)]=types.get((det,z[2]%N==0),0)+1
print(f'b={b}: d == coords(g)+coords(sigma g sigma^-1) for {checked-bad}/{checked};  sigma*(eps W)^-1 / scalar : (det, in Gamma0(N)) -> {types}')
