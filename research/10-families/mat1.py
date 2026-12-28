import sympy as sp
exec(open('sym1.py').read().replace('print(sp.simplify(J-Sg/u))',''))
Z=sp.Matrix([[1,-d],[-d,-1]])
lam=-(X**2*u**4-X**2*u**2+X**2-u**2)/(X*u**2*(u-1)*(u+1))
M=sp.simplify(GJ*Z-GS/u)
print([sp.factor(x) for x in M])
