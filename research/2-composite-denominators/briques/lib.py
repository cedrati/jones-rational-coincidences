from flint import fmpz_poly
from math import gcd
def digits(a,s):
    # negative CF of (a mod s)/s + 1 , all c>=2
    r=a%s+s; t=s; c=[]
    while t:
        k=-(-r//t); c.append(k); r,t=t,k*t-r
    return c
def qint(c): return fmpz_poly([1]*c)
def mat(cs):
    M=[[fmpz_poly([1]),fmpz_poly([0])],[fmpz_poly([0]),fmpz_poly([1])]]
    for c in cs:
        A=[[qint(c),fmpz_poly([0]*(c-1)+[-1])],[fmpz_poly([1]),fmpz_poly([0])]]
        M=[[M[i][0]*A[0][j]+M[i][1]*A[1][j] for j in range(2)] for i in range(2)]
    return M
def Spoly(a,s): return mat(digits(a,s))[1][0]
def inv(a,s): return pow(a,-1,s)
def rev(p):
    c=p.coeffs(); return fmpz_poly(c[::-1])
def intmat(cs):
    M=[[1,0],[0,1]]
    for c in cs:
        A=[[c,-1],[1,0]]
        M=[[M[i][0]*A[0][j]+M[i][1]*A[1][j] for j in range(2)] for i in range(2)]
    return M
def rcf(a,s):
    a%=s; out=[]
    while s:
        out.append(a//s); a,s=s,a%s
    return out[1:]  # a/s in (0,1): [0; out]
