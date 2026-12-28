import sympy as sp
d,x0,x1,x2,x3=sp.symbols('d x0 x1 x2 x3')
X=sp.Matrix([[x0,x1],[x2,x3]]); adjX=sp.Matrix([[x3,-x1],[-x2,x0]])
H=sp.Matrix([[d,1],[-1,d]]); adjH=sp.Matrix([[d,-1],[1,d]]); N6=d**2+1
E=sp.diag(1,-1); Z=sp.Matrix([[1,-d],[-d,-1]])
NY=(H*adjX*adjH).T      # = N6*Y when det X=1 and unitary
diff=sp.expand(Z*X*Z - E*NY*E)
print('ZXZ - E(N6 Y)E =',diff)
detm=x0*x3-x1*x2-1
print([sp.factor(e) for e in diff])
# Theorem U goal with N6 Y substituted
w=sp.Matrix([1,-d]); e1=sp.Matrix([1,0])
K=X*Z
g=sp.expand(K.trace()*X*w - (X*E*NY*E*e1 - N6*e1))
print('goal',[sp.factor(e) for e in g])
