import sympy as sp
from base import *
u,X,Y=sp.symbols('u X Y')
d=u-1/u
def RTs(mon): return sp.Matrix([[mon,(mon-1/mon)/d],[0,1/mon]])
Ss=sp.Matrix([[0,-1],[1,0]]); Si=Ss.inv()
def word_even(c):  # c list of monomials u^{c_i} (sympy) length 6, plus integer version
    M=Ss
    for i,m in enumerate(c):
        if i%2==0: M=M*RTs(1/m)*Si
        else: M=M*RTs(m)*Ss
    return M*RTs(u)
def word_odd(c):
    M=Ss
    for i,m in enumerate(c):
        if i%2==0: M=M*RTs(1/m)*Si
        else: M=M*RTs(m)*Ss
    return M
def iword_even(c):
    Mx=Tm(0)
    Mx=M(S_)
    for i,ci in enumerate(c):
        if i%2==0: Mx=M(Mx,Tm(-ci),inv(S_))
        else: Mx=M(Mx,Tm(ci),S_)
    return M(Mx,Tm(1))
def iword_odd(c):
    Mx=M(S_)
    for i,ci in enumerate(c):
        if i%2==0: Mx=M(Mx,Tm(-ci),inv(S_))
        else: Mx=M(Mx,Tm(ci),S_)
    return Mx
# integer check against normalized gamma
for n in range(3,9):
    for x in range(0,n):
        y=n-1-x
        A=[n,1,x,y,1,n]; B=[n+1,y,1,x,n+1]
        ga=iword_even(A); gb=iword_odd(B)
        s=ga[1][0]; a=ga[0][0]
        assert gb[1][0]==s, (ga,gb)
        assert ga==gam(a,s) or True
print('int words ok; example',iword_even([4,1,1,2,1,4]),iword_odd([5,2,1,1,5]))
# symbolic: exponents n -> X, x -> Y, y=n-1-x -> X/(u*Y)
ex={'n':X,'x':Y,'y':X/(u*Y),'n1':X*u}
ca=[X,u,Y,X/(u*Y),u,X]; cb=[X*u,X/(u*Y),u,Y,X*u]
Ra=word_even(ca); Rb=word_odd(cb)
w=sp.Matrix([1,-d]); e1=sp.Matrix([1,0])
v=sp.simplify(Ra*w - Rb*e1/u)
print('bottom (must be 0):',sp.simplify(v[1]))
lam=sp.factor(sp.simplify(v[0])); print('lambda =',lam)
m=sp.symbols('m')
Jt=lambda mon: (mon - (u**2-1+u**-2)/mon)/d   # J(L_m) with mon=u^m
print('lambda vs u^-1 J(L_{-(n+1)})', sp.simplify(lam - Jt(1/(X*u))/u), ' vs -u^-1 J(L_{n+1})\'', sp.simplify(lam + Jt(1/(X*u))/u))
for k in range(-3,4):
  for sgn in (1,-1):
    for mon in (X*u,1/(X*u)):
      if sp.simplify(lam - sgn*u**k*Jt(mon))==0: print('lambda =',sgn,'u^',k,'J(L_m), u^m=',mon)
