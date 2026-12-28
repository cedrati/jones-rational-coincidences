import sympy as sp
u,x,y,z,w,x2,y2,z2,w2=sp.symbols('u x y z w x2 y2 z2 w2')
d=u-1/u
Hp=sp.Matrix([[d,1],[-1,d]])
cj=lambda M: M.subs(u,1/u)
T=sp.Matrix([[u,1],[0,1/u]]); S=sp.Matrix([[0,-1],[1,0]]); E=sp.diag(1,-1)
P=S*T; Q=P*E*cj(P)*E
print('P',P,'Q',Q)
G=sp.Matrix([[x,y],[z,w]]); G2=sp.Matrix([[x2,y2],[z2,w2]])
adj=lambda M: sp.Matrix([[M[1,1],-M[0,1]],[-M[1,0],M[0,0]]])
wm=sp.Matrix([1,-d]); e1=sp.Matrix([1,0])
LHS=G*P*E*adj(G2)*E*wm; RHS=e1-G*Q*adj(G)*e1
hyp=list(G2.T*Hp*G-Hp)
D=x*w-y*z
c=sp.symbols('c0:4')
for comp in range(2):
    tgt=sp.expand(LHS[comp]-RHS[comp])
    expr=sp.expand(tgt-sum(ci*h for ci,h in zip(c,hyp)))
    eqs=[expr.coeff(v) for v in (x2,y2,z2,w2)]
    sol=sp.solve(eqs,c,dict=True)[0]
    cp=[sp.factor(sp.simplify(sol[ci]*D)) for ci in c]
    rem=sp.expand(sp.simplify(tgt-sum(ci*h for ci,h in zip(cp,hyp))))
    num,den=sp.fraction(sp.together(rem))
    q,r=sp.div(sp.expand(num),D-1,x,y,z,w,x2,y2,z2,w2)
    print('comp',comp,'r=',sp.simplify(r),'den',den)
    print('coefs',cp); print('cdet',sp.factor(q/den))
