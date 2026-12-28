import sympy as sp
exec(open('sym1.py').read().replace('print(sp.simplify(J-Sg/u))',''))
w=sp.Matrix([1,-d]); e1=sp.Matrix([1,0])
v=sp.simplify(GJ*w-GS*e1/u)
print('defect vector', [sp.factor(x) for x in v])
