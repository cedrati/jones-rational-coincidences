from word import *
import sympy
def w2cf(w):
    out=[];prev=None
    for c in w:
        if c==prev: out[-1]+=1
        else: out.append(1); prev=c
    if w[0]=='R': out=[0]+out
    return out
def w2frac(w):
    M=wmat(w)  # at q=1
    ev=lambda p: int(sum(p.coeffs())) if p.coeffs() else 0
    return [[ev(M[i][j]) for j in range(2)] for i in range(2)]
def show(A,B,C,A2,B2,C2,T=5):
    for t in range(T):
        u=A+B*t+C; v=A2+B2*t+C2
        Mu=w2frac(u); Mv=w2frac(v)
        print(t,w2cf(u),w2cf(v),Mu,Mv,Sword(u)==Sword(v),sympy.factorint(Mu[1][0]+Mu[1][1]))
show('LLL','LLR','RLLLLRLL','LRL','LLR','RRRRLRRR')
