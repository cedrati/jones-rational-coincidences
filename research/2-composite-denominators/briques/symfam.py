import sympy as sp
q,P,Mm=sp.symbols('q P M',positive=True)
M2=sp.Matrix([[1+q,-q],[1,0]]); Pm,D=M2.diagonalize()
assert D==sp.diag(1,q)
def M2pow(X): return Pm*sp.diag(1,X)*Pm.inv()
def Mc(C): return sp.Matrix([[(C-1)/(q-1), -C/q],[1,0]])
def S_cf(cf):  # cf entries given as q^a expressions; odd length assumed generic
    M=sp.Matrix([[1+q,-q],[1,0]])  # leading digit 2
    r=len(cf)
    for i,X in enumerate(cf):
        if i%2==0: M=M*M2pow(X/q)          # 2^(a-1)
        else: M=M*(Mc(X*q**2) if i<r-1 else Mc(X*q))  # a+2 (a+1 if last)
    return sp.factor(sp.simplify(M[1,0]))
# sanity: compare numeric
from lib import Spoly
from fractions import Fraction
def num(cf):
    x=Fraction(0)
    for a in reversed(cf): x=1/(a+x)
    return Spoly(x.numerator,x.denominator)
test=[4,2,3,1,2]
e=S_cf([q**a for a in test]); 
pn=num(test); print("sanity", sp.expand(e - sum(int(c)*q**i for i,c in enumerate(pn.coeffs())))==0)
# family F-: [p+1,p-2,1,m,p] ~ [p-1,1,m,p+1,p-1]
L=S_cf([P*q,P/q**2,q,Mm,P]); R=S_cf([P/q,q,Mm,P*q,P/q])
print("F- identity:", sp.simplify(L-R)==0)
L=S_cf([P*q,P/q,Mm,q,P/q]); R=S_cf([P,Mm,q,P,P/q])
print("F+ identity:", sp.simplify(L-R)==0)
