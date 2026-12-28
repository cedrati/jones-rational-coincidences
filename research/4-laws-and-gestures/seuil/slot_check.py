"""Verify the slot formula  N d^2 J(X T^k Y) = N u^-k J_X J_Y - u^k L_X L*_Y  with
L_X = J_X + d J_{XS}, L*_Y = J_Y + d J_{SY}, J(x) = -d a'(rho(x)) for arbitrary x in SL2(Z)."""
import random
from jl import rho, divd, mul, add, neg, sh, DL
S=(0,-1,1,0)
def mm(x,y):return (x[0]*y[0]+x[1]*y[2],x[0]*y[1]+x[1]*y[3],x[2]*y[0]+x[3]*y[2],x[2]*y[1]+x[3]*y[3])
def Tk(k): return (1,k,0,1)
def Jm(x):
    M,n=rho(x)
    P=neg(M[3])
    if n>=1: return divd(P,n-1)
    return mul(P,DL)   # n=0: rho = M, J=-d*a'
Nn={2:1,0:-1,-2:1}
def word(L):
    x=(1,0,0,1)
    for a in L: x=mm(mm(x,S),Tk(a))
    return x
random.seed(5);ok=0
for _ in range(300):
    X=word([random.randint(-4,4) for _ in range(random.randint(1,4))]); Y=mm(S,word([random.randint(-4,4) for _ in range(random.randint(0,4))]))
    k=random.randint(-5,5)
    lhs=mul(mul(Nn,mul(DL,DL)),Jm(mm(mm(X,Tk(k)),Y)))
    LX=add(Jm(X),mul(DL,Jm(mm(X,S)))); LY=add(Jm(Y),mul(DL,Jm(mm(S,Y))))
    rhs=add(sh(mul(Nn,mul(Jm(X),Jm(Y))),-k),neg(sh(mul(LX,LY),k)))
    assert lhs==rhs,(X,Y,k); ok+=1
print("slot formula OK",ok)
