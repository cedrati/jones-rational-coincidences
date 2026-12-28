# rho_u representation, exact Laurent polys in u stored as dict exp->coeff
from base import *
def lmul(p,r):
    o={}
    for i,x in p.items():
        for j,y in r.items(): o[i+j]=o.get(i+j,0)+x*y
    return {k:v for k,v in o.items() if v}
def ladd(p,r):
    o=dict(p)
    for k,v in r.items(): o[k]=o.get(k,0)+v
    return {k:v for k,v in o.items() if v}
def mm(X,Y): return [[ladd(lmul(X[i][0],Y[0][j]),lmul(X[i][1],Y[1][j])) for j in range(2)] for i in range(2)]
Sm=[[{},{0:-1}],[{0:1},{}]]
Tm=[[{1:1},{0:1}],[{},{-1:1}]]
Ti=[[{-1:1},{0:-1}],[{},{1:1}]]
def gamma_rho(a,s):
    a%=s; c=hj(a+s,s)
    G=[[{0:1},{}],[{},{0:1}]]
    for k in c:
        for _ in range(k): G=mm(G,Tm)
        G=mm(G,Sm)
    return mm(mm(Ti,G),Tm)
def hder(p,k): return sum(v*e**k for e,v in p.items())
