import sympy as sp
u=sp.symbols('u')
T=sp.Matrix([[u,1],[0,1/u]]); S=sp.Matrix([[0,-1],[1,0]])
h=sp.symbols('h0:4'); H=sp.Matrix(2,2,h)
cj=lambda M: M.subs(u,1/u)
eqs=list(cj(T).T*H*T-H)+list(cj(S).T*H*S-H)
print(sp.solve(eqs,h,dict=True))
# also try bilinear (non-hermitian) invariant form: X^T H X = H
eqs2=list(T.T*H*T-H)+list(S.T*H*S-H)
print(sp.solve(eqs2,h,dict=True))
