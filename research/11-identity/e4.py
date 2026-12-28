import sympy as sp
from base import *
u=sp.symbols('u')
def tosym(Mx): return sp.Matrix(2,2,lambda i,j: sum(v*u**e for e,v in Mx[i][j].items()))
def R(g): return tosym(rho(g))
Kg=sp.Matrix([[ (u-1/u)/u, 1/u],[1/u,-u**2]])
M0=sp.simplify(R(U_).inv()*Kg)
print('M0',M0)
E=sp.diag(1,-1)
def Kw(W): return sp.simplify(R(W)*M0)
def Qw(W): return sp.simplify(R(imul(W,bar(W))))
import itertools
for W in [U_, M(U_,Tm(1)), M(Tm(1),U_), M(S_,Tm(2)), M(S_,Tm(3)), M(S_,Lm(1)), M(U_,Lm(2)), ((2,1),(1,1)),((1,1),(1,2)),((3,1),(2,1))]:
    K=Kw(W); Q=Qw(W); com=sp.simplify(K*Q-Q*K)
    t=W[0][0]-W[1][1]
    print(W,'twtr',t,'commute', com==sp.zeros(2,2), 'trK',sp.factor(K.trace()))
