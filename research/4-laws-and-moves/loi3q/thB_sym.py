import sympy as sp
from symlib import q,S_cf
P,Mm=sp.symbols('P M',positive=True)
L=S_cf([P*q,P/q**2,q,Mm,P]); R=S_cf([P/q,q,Mm,P*q,P/q]); print("B- :",sp.simplify(L-R)==0)
L=S_cf([P*q,P/q,Mm,q,P/q]); R=S_cf([P,Mm,q,P,P/q]); print("B+ :",sp.simplify(L-R)==0)
