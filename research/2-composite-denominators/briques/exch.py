import sys, ast
from lib import *
from flint import fmpz_poly
from collections import Counter
q=fmpz_poly([0,1]); one=fmpz_poly([1])
def negd(u):
    d=[2]
    for i,a in enumerate(u):
        if i%2==0: d+= [2]*(a-1)
        else: d.append(a+2 if i<len(u)-1 else a+1)
    return d
def norm(p):
    c=list(p.coeffs())
    while c and c[0]==0: c=c[1:]
    if c and c[-1]<0: c=[-x for x in c]
    return tuple(c)
Sq=[[fmpz_poly([0]),None],[fmpz_poly([1]),fmpz_poly([0])]]
def quad(u,i):
    # returns (alpha-product factors, beta-product factors) for slot i of regular cf u
    d=negd(u)
    # locate slot in negative digits
    pos=1
    for j,a in enumerate(u):
        if j==i: break
        pos+= (a-1) if j%2==0 else 1
    if i%2==1:  # T-slot: digit d[pos]=u[i]+2 ; M(c)=T^c S_q
        X=mat(d[:pos]); Yr=mat(d[pos+1:])
        # Y = S_q * Yr ; S_q=(0,-1/q;1,0): first column of Y = (-1/q * Yr[1][0], Yr[0][0]) -> scale by q: (-Yr10, q Yr00) (unit)
        RY=-Yr[1][0]; SY=q*Yr[0][0]
        SX=X[1][0]; DX=X[1][1]
        return ((norm(SX+(one-q)*DX),norm(SY)),(norm(SX),norm(SY+(q-one)*RY)),'T')
    else:      # P-slot: block M(2)^(a-1) starting at pos
        X=mat(d[:pos]); Y=mat(d[pos+u[i]-1:])
        SX=X[1][0]; DX=X[1][1]; RY=Y[0][0]; SY=Y[1][0]
        return ((norm(SX+DX),norm(RY-q*SY)),(norm(q*SX+DX),norm(RY-SY)),'P')
stat=Counter(); ex={}
for line in open(sys.argv[1]):
    t=line.split(None,4)
    if t[3]=='0': continue
    u,i,v,j=ast.literal_eval(t[4])
    A=quad(u,i); B=quad(v,j)
    def same(x,y): return x==y
    a1,a2=A[0]; b1,b2=A[1]; c1,c2=B[0]; d1,d2=B[1]
    # check products equal (sanity)
    P=lambda t:fmpz_poly(list(t))
    assert norm(P(a1)*P(a2))==norm(P(c1)*P(c2)) and norm(P(b1)*P(b2))==norm(P(d1)*P(d2)), (t[:3])
    def kind(x1,x2,y1,y2):
        if x1==y1 and x2==y2: return 'same'
        if x1==y2 and x2==y1: return 'cross'
        return 'factor'
    k=(A[2]+B[2],kind(a1,a2,c1,c2),kind(b1,b2,d1,d2))
    stat[k]+=1
    ex.setdefault(k,t[:3])
for k,v in stat.most_common(): print(k,v,ex[k])
