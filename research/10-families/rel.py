import sympy as sp
exec(open('sym2.py').read().split("print('gamma_J=")[0])
E=sp.diag(1,-1)
inv=lambda M: sp.expand(M.adjugate())
bar=lambda M: E*M*E
for name,M in [('A^-1 B',inv(A)*B),('B A^-1',B*inv(A)),('A Abar',A*bar(A)),('A^-1 Bbar',inv(A)*bar(B)),('B^-1 Abar',inv(B)*bar(A)),('A Bbar^-1', A*inv(bar(B))),('Abar^-1 B',inv(bar(A))*B),('A^-1 B^-1bar',inv(A)*bar(inv(B))), ('B Abar', B*bar(A)),('A Bbar',A*bar(B))]:
    M=sp.expand(M); print(name, [sp.factor(x) for x in M], 'tr',sp.factor(M.trace()))
