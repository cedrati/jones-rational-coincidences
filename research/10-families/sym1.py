import sympy as sp
u,X,Y=sp.symbols('u X Y')
d=u-1/u
def RT(m): # m = monomial u^n
    return sp.Matrix([[m,(m-1/m)/d],[0,1/m]])
S=sp.Matrix([[0,-1],[1,0]]); Si=S.inv()
def gamJ(c):  # 6-term cf -> gamma_a = S Mbar T
    M=S
    sg=-1
    for i,ci in enumerate(c):
        M=M*RT(ci**sg)*(Si if i%2==0 else S); sg=-sg
    return M*RT(u)
def gamS(c):  # 5-term cf -> gamma_b = R Pi
    M=sp.eye(2)
    for i,ci in enumerate(c):
        if i%2==0: M=M*S*RT(1/ci)*Si
        else: M=M*RT(ci)
    return M
def Jf(G): return sp.simplify((G*RT(u)).trace()-u*G.trace())
P,K=X,Y
cJ=[P,K,u**-1*1,K*P/u,1,P/u]   # u^{c} monomials: c=[p,k,1,k+p-1,1,p-1]
cJ=[X,Y,u,X*Y/u,u,X/u]
cS=[X,X*Y*u,Y,u,X/u]           # [p,k+p+1,k,1,p-1]
GJ=gamJ(cJ); GS=gamS(cS)
J=Jf(GJ); Sg=GS[1,0]
print(sp.simplify(J-Sg/u))
# integer check of matrices
