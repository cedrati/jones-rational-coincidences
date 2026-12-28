"""S_{a/p}(q): denominator of the q-rational of Morier-Genoud and Ovsienko, exact polynomials.
[a1..an] negative continued fraction: M_q = prod ([c]_q, -q^(c-1); 1, 0); R/S = first column."""
from collections import defaultdict
def qint(c):return [1]*c
def add(x,y):
    n=max(len(x),len(y));return [(x[i] if i<len(x) else 0)+(y[i] if i<len(y) else 0) for i in range(n)]
def mul(x,y):
    r=[0]*(len(x)+len(y)-1) if x and y else []
    for i,a in enumerate(x):
        for j,b in enumerate(y):r[i+j]+=a*b
    return r
def trim(x):
    while x and x[-1]==0:x=x[:-1]
    return x
def RS(r,s):
    c=[]
    while s:k=-(-r//s);c.append(k);r,s=s,k*s-r
    R,S=[1],[]                       # last column vector (1,0)
    for k in reversed(c):R,S=trim(add(mul(qint(k),R),[-v for v in mul([0]*(k-1)+[1],S)])),R
    return R,S
# the published example: S_{5/24}=S_{11/24} = q^8+2q^7+3q^6+4q^5+4q^4+4q^3+3q^2+2q+1 ; S_{7/5}=q^3+2q^2+q+1
print(RS(5+24,24)[1],RS(11+24,24)[1],RS(7,5)[1])
from math import gcd
bad=0;n=0;extra=[]
for p in range(3,260):
    D=defaultdict(list)
    for a in range(1,p):
        if gcd(a,p)==1:D[tuple(RS(a+p,p)[1])].append(a)
    pr=all(p%k for k in range(2,int(p**.5)+1))
    for L in D.values():
        for i in range(len(L)):
            for j in range(i):
                a,b=L[i],L[j];n+=1;ta=(a+pow(a,-1,p))**2%p;tb=(b+pow(b,-1,p))**2%p
                if ta!=tb:bad+=1
                if (a*b+1)%p:extra.append((p,b,a)); assert not pr,(p,a,b)
print('equal pairs',n,' violations of (a+1/a)^2 = (b+1/b)^2 mod p :',bad,' pairs with ab != -1 (all composite):',len(extra),extra[:14])
