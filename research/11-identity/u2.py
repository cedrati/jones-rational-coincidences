from u1 import *
import sympy as sp
u=sp.symbols('u')
random.seed(5); cnt=0; pal=0; nd=0
ex=[]
for it in range(200):
    s=random.randint(2,300); a=random.randint(1,s-1)
    if gcd(a,s)!=1: continue
    g=gam(a,s); r=sp.cancel(divide(tau(g),N6))
    num,den=sp.fraction(r)
    if sp.Poly(den,u).degree()>0 and not (den.is_Pow or den==u or den.is_Mul and all(f.is_Pow or f==u for f in den.args)) : nd+=1; continue
    cnt+=1
    rs=sp.simplify(r.subs(u,1/u)-r)
    if rs==0: pal+=1
    elif len(ex)<5: ex.append((g,sp.factor(r)))
print('Laurent',cnt,'nondiv',nd,'palindromic',pal); print(ex)
