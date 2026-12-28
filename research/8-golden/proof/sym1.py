import sympy as sp
u,x,y,z=sp.symbols('u x y z')
w=(1+y*z)/x
d=u-1/u
H=sp.Matrix([[1,1/d],[-1/d,1]])
cj=lambda M: M.subs(u,1/u)
T=sp.Matrix([[u,1],[0,1/u]]); S=sp.Matrix([[0,-1],[1,0]])
assert sp.simplify(cj(T).T*H*T-H)==sp.zeros(2) and sp.simplify(cj(S).T*H*S-H)==sp.zeros(2)
E=sp.diag(1,-1)
P=S*T  # rho(U), U=ST
G=sp.Matrix([[x,y],[z,w]])
Gp=H.T.inv()*G.inv().T*H.T     # = G' for G in the image
gam=G*P*E*Gp.inv()*E
gg=G*P*E*cj(P)*E*G.inv()
l=sp.Matrix([[0,1]]); wm=sp.Matrix([1,-d]); e1=sp.Matrix([1,0])
LHS=sp.simplify((l*gam*wm)[0]); RHS=sp.simplify((l*gg*e1)[0])
print(sp.factor(LHS)); print(sp.factor(RHS)); print('ratio',sp.simplify(LHS/RHS))
