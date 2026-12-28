import sympy as sp, random
u=sp.symbols('u'); d=u-1/u; N=u**2-1+u**-2
rS=sp.Matrix([[1,1],[-N,-1]])/d; 
def rT(k): return sp.Matrix([[u**k,0],[0,u**-k]])
def rw(L):  # word S T^a1 S T^a2 ...
    M=sp.eye(2)
    for a in L: M=M*rS*rT(a)
    return M
J=lambda M: sp.simplify(-d*M[1,1])
random.seed(3); ok=0
for _ in range(60):
    X=rw([random.randint(-3,3) for _ in range(random.randint(1,3))]); Y=rS*rw([random.randint(-3,3) for _ in range(random.randint(0,3))])
    k=random.randint(-4,4)
    lhs=N*d*J(X*rT(k)*Y)
    LX=J(X)+d*J(X*rS); LY=J(Y)+d*J(rS*Y)
    rhs=u**k*LX*LY-N*u**-k*J(X)*J(Y)
    assert sp.simplify(lhs-rhs)==0; ok+=1
print("slot formula symbolic OK",ok)
