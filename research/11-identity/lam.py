from base import *
import sys, pickle
from math import gcd
def J(g): M=rho(g); return add(M[1][0],mul(DEL,M[1][1]),-1)
def lam_of(s,a,b):
    Ma=rho(gam(a,s)); Mb=rho(gam(b,s))
    Jv=add(Ma[1][0],mul(DEL,Ma[1][1]),-1)
    if Jv!=sc(Mb[1][0],1,-1): return None
    top=add(Ma[0][0],mul(DEL,Ma[0][1]),-1)
    return add(top,sc(Mb[0][0],1,-1),-1)
def knotJ(c,d):
    # J of gamma=(c,*;d,c*) normalised, d>0
    if d==1: return J(((1,0),(1,1)))
    return J(gam(c,d))
def ident(lmb,d):
    """list of c in (0,d) coprime with J(c/d) ~ lambda up to unit (direct) or mirror"""
    res=[]
    nl=norm(lmb); nlm=norm(prime(lmb))
    for c in range(0 if d==1 else 1, max(d,1)):
        if gcd(c,d)!=1: continue
        k=norm(knotJ(c,d))
        if k==nl: res.append((c,'d'))
        elif k==nlm: res.append((c,'m'))
    return res
