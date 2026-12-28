# letter-word model: regular CF [a1..an] of x in (0,1) -> x = 0 + 1/(a1+...)
from flint import fmpz_poly
from lib import *
q=fmpz_poly([0,1]); one=fmpz_poly([1]); zero=fmpz_poly([0])
R=[[q,one],[zero,one]]; L=[[q,zero],[q,one]]
def mul(A,B): return [[A[i][0]*B[0][j]+A[i][1]*B[1][j] for j in range(2)] for i in range(2)]
def wmat(w):
    M=[[one,zero],[zero,one]]
    for ch in w: M=mul(M,R if ch=='R' else L)
    return M
def cf2word(cf):  # x=[0;a1,...,an]: L^{a1} R^{a2} ... ? test
    return ''.join(('L' if i%2==0 else 'R')*c for i,c in enumerate(cf))
def strip(p):
    c=[int(x) for x in p.coeffs()]
    i=0
    while i<len(c) and c[i]==0: i+=1
    return fmpz_poly(c[i:])
def forms(cf):
    out=[list(cf)]
    if cf[-1]>1: out.append(list(cf[:-1])+[cf[-1]-1,1])
    elif len(cf)>1: out.append(list(cf[:-2])+[cf[-2]+1])
    return out
def Sword(w):
    # entry depends on last letter
    M=wmat(w)
    return strip(M[1][0] if w[-1]=='L' else M[1][1])
def allwords(a,s):
    nums=[a%s,(-inv(a,s))%s,(s-a)%s,inv(a,s)%s]
    W=[]
    for x in nums:
        for f in forms(rcf(x,s)): W.append((x,cf2word(f)))
    return W
