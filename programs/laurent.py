"""Exact arithmetic with the matrices B_n of Lawrence and Rosenstein, Laurent polynomials in u."""
import sympy as sp
u=sp.symbols('u')
# matrices [[a, i b],[i c, d]] with a, b, c, d Laurent polynomials in u, as dictionaries
def mu(p,q,s=1):
    r={}
    for i,x in p.items():
        for j,y in q.items():r[i+j]=r.get(i+j,0)+s*x*y
    return r
def pl(p,q):
    r=dict(p)
    for i,x in q.items():r[i]=r.get(i,0)+x
    return {i:x for i,x in r.items() if x}
def B(n):
    if n==0:return ({},{0:1},{0:1},{})
    s=1 if n>0 else -1;return ({abs(n)-1-2*k:s for k in range(abs(n))},{-n:1},{n:1},{})
def seq(p,q):# p/q = n_k - 1/(n_{k-1} - ...): returns [n_k,...,n_1]
    a=[]
    while q:
        n=-(-p//q);a.append(n);p,q=q,n*q-p
    return a
def mat(p,q):
    M=({0:1},{},{},{0:1})
    for n in seq(p,q):
        a,b,c,d=M;e,f,g,h=B(n);M=(pl(mu(a,e),mu(b,g,-1)),pl(mu(a,f),mu(b,h)),pl(mu(c,e),mu(d,g)),pl(mu(c,f,-1),mu(d,h)))
    return M
def alpha(p,q):return mat(p,q)[0]
def J(p,q):
    M=mat(p,q);return pl(M[0],mu({-1:-1,1:1},M[2]))
def lp(p):
    m=min(p);P=sp.Poly({(i-m,):x for i,x in p.items()},u);return P if P.LC()>0 else -P
def ky(p):
    m=min(p);k=max(p);s=1 if p[k]>0 else -1;return tuple(sorted((i-m,s*x) for i,x in p.items()))
star=lambda P:(lambda c:sp.Poly(c if c[0]>0 else [-x for x in c],u))(P.all_coeffs()[::-1])
def product(seq_):
    M=({0:1},{},{},{0:1})
    for n in seq_:
        a,b,c,d=M;e,f,g,h=B(n);M=(pl(mu(a,e),mu(b,g,-1)),pl(mu(a,f),mu(b,h)),pl(mu(c,e),mu(d,g)),pl(mu(c,f,-1),mu(d,h)))
    return M
def fraction(s):# (p, q) with p/q = s[0] - 1/(s[1] - 1/(...))
    p,q=1,0
    for n in reversed(s):p,q=n*p-q,p
    return (p,q) if p>=0 else (-p,-q)
