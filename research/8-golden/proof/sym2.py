import sympy as sp
u=sp.symbols('u'); d=u-1/u
H=sp.Matrix([[1,1/d],[-1/d,1]])
cj=lambda M: M.subs(u,1/u)
T=sp.Matrix([[u,1],[0,1/u]]); S=sp.Matrix([[0,-1],[1,0]]); E=sp.diag(1,-1)
J0=sp.Matrix([[0,1],[-1,0]])
P=S*T; Q=P*E*cj(P)*E
wm=sp.Matrix([1,-d]); e1=sp.Matrix([1,0]); l=sp.Matrix([[0,1]])
X1=sp.simplify(P*E*H.T.inv()*J0.inv()); v1=sp.simplify(J0*H.T*E*wm)
print('P',P,'Q',sp.simplify(Q)); print('X1',X1,'v1',v1.T)
print('X1+Q', sp.simplify(X1+Q))
