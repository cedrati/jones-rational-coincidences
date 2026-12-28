import sympy as sp
exec(open('f4sym.py').read().split('# integer check')[0])
X=sp.symbols('X')
ca=[X,X*u,u,X,X/u,X*u**2]; cb=[X,X*u**3,X/u,X,X*u**2]
Ra=word_even(ca); Rb=word_odd(cb)
w=sp.Matrix([1,-d]); e1=sp.Matrix([1,0])
v=sp.simplify(Ra*w - Rb*e1/u)
print('bottom:',sp.simplify(v[1]))
lam=sp.factor(sp.simplify(v[0])); print('lambda=',lam)
Jt=lambda mon: (mon - (u**2-1+u**-2)/mon)/d
for k in range(-4,5):
  for sgn in (1,-1):
    for mon in (X*u,1/(X*u)):
      if sp.simplify(lam - sgn*u**k*Jt(mon))==0: print('lambda =',sgn,'u^',k,'J(L_m), u^m=',mon)
