import sympy as sp
u,x,y,z,w,x2,y2,z2,w2=sp.symbols('u x y z w x2 y2 z2 w2')
d=u-1/u
H=sp.Matrix([[1,1/d],[-1/d,1]])
cj=lambda M: M.subs(u,1/u)
T=sp.Matrix([[u,1],[0,1/u]]); S=sp.Matrix([[0,-1],[1,0]]); E=sp.diag(1,-1)
P=S*T; Q=P*E*cj(P)*E
G=sp.Matrix([[x,y],[z,w]]); G2=sp.Matrix([[x2,y2],[z2,w2]])
adj=lambda M: sp.Matrix([[M[1,1],-M[0,1]],[-M[1,0],M[0,0]]])
wm=sp.Matrix([1,-d]); e1=sp.Matrix([1,0])
LHS=G*P*E*adj(G2)*E*wm; RHS=e1-G*Q*adj(G)*e1
hyp=list(G2.T*H*G-H)
c=sp.symbols('c0:4')
for comp in range(2):
    tgt=sp.expand(LHS[comp]-RHS[comp])
    expr=sp.expand(tgt-sum(ci*h for ci,h in zip(c,hyp)))
    eqs=[sp.expand(expr).coeff(v) for v in (x2,y2,z2,w2)]
    sol=sp.solve(eqs,c,dict=True)[0]
    rem=sp.simplify(expr.subs(sol).subs({x2:0,y2:0,z2:0,w2:0}))
    q,r=sp.div(sp.together(rem).as_numer_denom()[0], x*w-y*z-1, x,y,z,w)
    cd=sp.simplify(q/sp.together(rem).as_numer_denom()[1])
    print('comp',comp,'r=',r)
    print({k:sp.factor(v) for k,v in sol.items()}, 'cdet',sp.factor(cd))
    # check
    chk=sp.simplify(tgt-sum(sol[ci]*h for ci,h in zip(c,hyp))-cd*(x*w-y*z-1))
    print('check',chk)
