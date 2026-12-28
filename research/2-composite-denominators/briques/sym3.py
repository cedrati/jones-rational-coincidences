import sympy as sp
q,A,B,K=sp.symbols('q A B K',positive=True)
M2=sp.Matrix([[1+q,-q],[1,0]])
P,D=M2.diagonalize()
def M2pow(X):  # X = q^k
    return sp.simplify(P*sp.diag(*[1 if d==1 else X for d in D.diagonal()])*P.inv()) if True else None
print(D)
def Mc(C): # C=q^c
    return sp.Matrix([[(C-1)/(q-1), -C/q],[1,0]])
# [1;n,m,n] -> M2^n M(m+2) M2^(n-1)
M=M2pow(A)*Mc(B*q**2)*M2pow(A/q)
S=sp.factor(sp.simplify(M[1,0]))
print("S[n,m,n] =",S)
guess=(A-1)/(q-1)*(1+q*(B-1)/(q-1)*(A-1)/(q-1)+A*B)
print("guess ok:",sp.simplify(S-guess)==0)
# family identity: n=k+3,m=k vs n=k+1,m=k+4 ; A=q^n
S1=guess.subs({A:K*q**3,B:K}); S2=guess.subs({A:K*q,B:K*q**4})
print("family identity:",sp.simplify(S1-S2)==0)
print(sp.factor(S1))
