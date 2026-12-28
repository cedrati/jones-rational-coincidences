import sympy as sp
d,x,y,z,w,x2,y2,z2,w2=sp.symbols('d x y z w x2 y2 z2 w2')
X=sp.Matrix([[x,y],[z,w]]); Y=sp.Matrix([[x2,y2],[z2,w2]])
H=sp.Matrix([[d,1],[-1,d]]); E=sp.diag(1,-1); Z=sp.Matrix([[1,-d],[-d,-1]]); N6=d**2+1
Uh=Y.T*H*X-H; D=x*w-y*z-1
adjX=sp.Matrix([[w,-y],[-z,x]]); adjH=sp.Matrix([[d,-1],[1,d]])
# N6*Y^T = H adjX adjH + Uh adjX adjH - D Y^T H adjH   (identity)
chk=sp.expand(N6*Y.T-(H*adjX*adjH+Uh*adjX*adjH-D*Y.T*H*adjH)); print('chk',chk)
def coeffs(goal):
    # goal linear in Y entries with factor N6: find poly c_ij for Uh_ij and cD
    goal=sp.expand(goal)
    ys=[x2,y2,z2,w2]
    # substitute N6*Y -> expression : write goal = A + sum_k g_k * yk ; need g_k divisible by N6
    A=goal.subs({v:0 for v in ys}); res={}
    YT_expr=(H*adjX*adjH+Uh*adjX*adjH-D*Y.T*H*adjH)   # equals N6*Y^T
    tot=A; cU=sp.zeros(2,2); cD=0
    Ysym=sp.symbols('Y0:4'); 
    for k,(i,j) in enumerate([(0,0),(0,1),(1,0),(1,1)]):
        g=sp.cancel(sp.diff(goal,ys[k])/N6)
        assert sp.fraction(g)[1]==1, g
        # ys[k]=Y[i,j] = Y^T[j,i]
        # N6*Y^T[j,i] = (H adjX adjH)[j,i] + sum_ab Uh[a,b]*(adjX adjH)... 
        M1=(H*adjX*adjH)[j,i]; tot+= g*M1
        P=adjX*adjH
        for a in range(2):
            for b in range(2):
                # (Uh*P)[j,i] = sum_b Uh[j,b]P[b,i]
                pass
        for b in range(2): cU[j,b]+= g*P[b,i]
        cD+= -g*(Y.T*H*adjH)[j,i]
    rest=sp.expand(tot)
    q,r=sp.div(rest,D,x,y,z,w) if rest!=0 else (0,0)
    return cU,cD,rest
for comp in range(2):
    goal=((X*Z).trace()*X*sp.Matrix([1,-d]) - N6*(X*E*Y*E*sp.Matrix([1,0])-sp.Matrix([1,0])))[comp]
    cU,cD,rest=coeffs(goal)
    # rest should be multiple of D
    qq=sp.cancel(rest/D); print('comp',comp,'rest/D =',sp.factor(qq))
    full=sp.expand(goal-(sum(cU[a,b]*Uh[a,b] for a in range(2) for b in range(2))+(cD+qq)*D))
    print(' verify',full)
    print(' cU',[sp.factor(cU[a,b]) for a in range(2) for b in range(2)],' cD',sp.factor(cD+qq))
