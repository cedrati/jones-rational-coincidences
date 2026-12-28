# exact integer tools: S_{a/s}(q), derivatives, Dedekind sums
from fractions import Fraction as F
from math import gcd
def pmul(p,r):
    out=[0]*(len(p)+len(r)-1)
    for i,x in enumerate(p):
        if x:
            for j,y in enumerate(r): out[i+j]+=x*y
    return out
def padd(p,r):
    n=max(len(p),len(r)); return [(p[i] if i<len(p) else 0)+(r[i] if i<len(r) else 0) for i in range(n)]
def trim(p):
    while len(p)>1 and p[-1]==0: p=p[:-1]
    return p
def hj(r,t):  # negative CF of r/t, r>t>0
    c=[]
    while t:
        k=(r+t-1)//t; c.append(k); r,t=t,k*t-r
    return c
def Spoly(a,s):
    a%=s
    if s==1: return [1]
    c=hj(a+s,s)
    # product M(c1)...M(cl), M(c)=([c],-q^{c-1};1,0)
    A,B,C,D=[1],[0],[0],[1]
    for k in c:
        qc=[1]*k; mq=[0]*(k-1)+[-1]
        A,B,C,D=padd(pmul(A,qc),B),pmul(A,mq),padd(pmul(C,qc),D),pmul(C,mq)
    return trim(C)
def inv(a,s): return pow(a,-1,s) if s>1 else 0
def ded(a,s):  # classical Dedekind sum s(a,s)
    def saw(x):
        x=F(x); f=x-(x.numerator//x.denominator)
        return F(0) if f==0 else f-F(1,2)
    return sum(saw(F(n,s))*saw(F(a*n,s)) for n in range(1,s))
def moments(p,k): return [sum(c*j**m for j,c in enumerate(p)) for m in range(k)]
def ders(p,k):  # p^{(m)}(1)/1, m=0..k-1
    out=[]
    for m in range(k):
        t=0
        for j,c in enumerate(p):
            f=1
            for i in range(m): f*=(j-i)
            t+=c*f
        out.append(t)
    return out
def Bb(k,x):
    x=F(x); x=x-(x.numerator//x.denominator)
    if k==1: return F(0) if x==0 else x-F(1,2)
    if k==2: return x*x-x+F(1,6)
    if k==3: return x**3-F(3,2)*x**2+F(1,2)*x
def s13(a,c): return sum(Bb(1,F(n,c))*Bb(3,F(a*n,c)) for n in range(1,c))
def s22(a,c): return sum(Bb(2,F(n,c))*Bb(2,F(a*n,c)) for n in range(1,c))
