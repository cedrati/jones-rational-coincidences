import sympy as sp
from ql import *
u=sp.symbols('u'); d=u-1/u; N=u**2-1+u**-2
S2=sp.Matrix([[1,1],[-N,-1]])/d; T2=sp.diag(u,1/u); Ti=sp.diag(1/u,u)
def rho2(g):
    M=sp.eye(2)
    for x in word(g):
        if x[0]=='T': M=M*(T2**x[1] if x[1]>=0 else Ti**(-x[1]))
        elif x[0]=='S': M=M*S2
        else:
            k=x[1]*x[2]; M=M*(T2**k if k>=0 else Ti**(-k))*x[1]
    return M
def L2s(p): return sum(c*u**e for e,c in p.items())
ok=0;tot=0
for s,a in [(7,2),(7,3),(12,5),(13,5),(24,11),(49,13),(31,12)]:
    M=rho2(gam(a,s)); _,_,C,D,J=entries(a,s)
    Sg,Jg=L2s(C),L2s(J); Sgp=Sg.subs(u,1/u); Jgp=Jg.subs(u,1/u)
    chk=[sp.simplify(M[1,1]+Jg/d), sp.simplify(M[0,0]-Jgp/d), sp.simplify(M[0,1]-Sgp/d), sp.simplify(M[1,0]+N*Sg/d)]
    tot+=1; ok+= all(c==0 for c in chk)
print('model 2: d=-J/delta, a=J\'/delta, b=Sigma\'/delta, c=-N Sigma/delta :',ok,'/',tot)
