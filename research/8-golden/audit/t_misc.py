import sympy as sp
p,q,r,t=sp.symbols('p q r t')
g=sp.Matrix([[p,q],[r,t]]); eps=sp.diag(1,-1); U=sp.Matrix([[0,-1],[1,1]])
gb=eps*g*eps; gbinv=gb.adjugate()  # inverse si det=1
M=(g*U*gbinv).expand()
F=sp.Matrix([[q*t+q*r-p*r,q**2+q*p-p**2],[t**2+t*r-r**2,t*q+t*p-r*p]])
print('g U ḡ^{-1} (adj) - formule =',sp.simplify(M-F))
# char poly of N = γ ε for γ=(a,b;c,a+1), det -1
a,b,c,x=sp.symbols('a b c x')
N=sp.Matrix([[a,b],[c,a+1]])*eps
print('charpoly N:',sp.factor(N.charpoly(x).as_expr().subs(b*c,a*(a+1)-1)), ' trace',N.trace())
# counts
def gold(s): return [a for a in range(1,s) if (a*a+a-1)%s==0]
print('nb paires dorées s<1500:',sum(len(gold(s)) for s in range(2,1500)))
from sympy import factorint
bad=[]
for s in range(2,5000):
    has=bool(gold(s)); f=factorint(s)
    pred= all(pp%5 in (1,4) for pp in f if pp!=5) and f.get(5,0)<=1
    if has!=pred: bad.append(s)
print('critère arithmétique (premiers ±1 mod 5, 5 au plus une fois) vs existence racine, s<5000, écarts:',bad[:10])
