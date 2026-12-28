import sympy as sp
q=sp.symbols('q',positive=True)
M2=sp.Matrix([[1+q,-q],[1,0]]); Pm,D=M2.diagonalize(); assert D==sp.diag(1,q)
def M2pow(X): return Pm*sp.diag(1,X)*Pm.inv()
def Mc(C): return sp.Matrix([[(C-1)/(q-1), -C/q],[1,0]])
def S_cf(cf):
    """cf = regular CF [a1..ar] of x in (0,1), each entry given as q**a (symbolic allowed)"""
    M=sp.Matrix([[1+q,-q],[1,0]]); r=len(cf)
    for i,X in enumerate(cf):
        if i%2==0: M=M*M2pow(X/q)
        else: M=M*(Mc(X*q**2) if i<r-1 else Mc(X*q))
    return sp.simplify(M[1,0])
