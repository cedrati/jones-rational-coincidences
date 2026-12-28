"""Hecke decomposition of H_1(X0(b^2),Q) and position of the d vectors.
usage: python3 hecke.py b [ell...]"""
import sys,pickle
from math import gcd
from lib import *
import flint
b=int(sys.argv[1]);N=b*b;M=X0(N);G=M.gens()
V=[M.cls(x) for x in G];B=[]
for v in V:
    if rank(B+[v])>len(B):B.append(v)
r=len(B);assert r==2*M.g
Bm=flint.fmpq_mat(B);BBt=Bm*Bm.transpose()
def coord(v):
    c=BBt.solve(Bm*flint.fmpq_mat([[x] for x in v]));back=c.transpose()*Bm
    assert all(back[0,j]==v[j] for j in range(len(v)));return [c[i,0] for i in range(r)]
Gc=flint.fmpq_mat([coord(v) for v in V]);GtG=Gc.transpose()*Gc
def matrix_of(img):
    Ic=flint.fmpq_mat(img);A=GtG.solve(Gc.transpose()*Ic);assert Gc*A==Ic;return A
def conj(x,s):
    a,b_,c,d=s;det=a*d-b_*c;y=mul(mul(s,x),(d,-b_,-c,a));assert all(e%det==0 for e in y);return tuple(e//det for e in y)
def T(l):
    Ms=[(1,j,0,l) for j in range(l)]+[(l,0,0,1)]
    def adj(m):a,b_,c,d=m;return (d,-b_,-c,a)
    img=[]
    for x in G:
        tot=[0]*len(M.cyc)
        for Mj in Ms:
            y0=mul(Mj,x);found=0
            for Mk in Ms:
                y=mul(y0,adj(Mk))
                if all(e%l==0 for e in y):
                    y=tuple(e//l for e in y)
                    if y[2]%N==0:
                        c=M.cls(y);tot=[a+b_ for a,b_ in zip(tot,c)];found+=1
            assert found==1,(x,Mj,found)
        img.append(coord(tot))
    return matrix_of(img)
I=flint.fmpq_mat(r,r,[int(i==j) for i in range(r) for j in range(r)])
ells=[int(a) for a in sys.argv[2:]] or [l for l in (2,3,5,7) if b%l][:2]
Ts={l:T(l) for l in ells}
for l in ells:
    for l2 in ells:assert Ts[l]*Ts[l2]==Ts[l2]*Ts[l]
eps=(1,0,0,-1);W=(0,-1,N,0)
def invol(s):
    return matrix_of([coord(M.cls(conj(x,s))) for x in G])
E=invol(eps);Wm=invol(W)
assert all(E*Ts[l]==Ts[l]*E and Wm*Ts[l]==Ts[l]*Wm for l in ells)
# decomposition by a random combination of the T's
import random
random.seed(1)
A=Ts[ells[0]]+3*Ts[ells[-1]] if len(ells)>1 else Ts[ells[0]]
cp=A.charpoly()
num=flint.fmpz_poly([int(c*cp.denom()) if False else 0 for c in [0]])
# charpoly over Q -> make integral
cq=flint.fmpq_poly(cp);den=1
for c in cq.coeffs():den=den*c.q//gcd(den,c.q)
ci=flint.fmpz_poly([int(c*den) for c in cq.coeffs()])
fac=ci.factor()[1]
def polyeval(f,A):
    R=flint.fmpq_mat(r,r);P=I
    for c in f.coeffs():
        R=R+P*int(c);P=P*A
    return R
comps=[]
for f,e in fac:
    K=polyeval(f,A)**e
    # kernel of K (row vectors v with vK=0): left null space
    Kt=K.transpose();den=1
    for x in Kt.entries():den=den*x.q//gcd(den,x.q)
    Kz=flint.fmpz_mat(r,r,[int(x*den) for x in Kt.entries()])
    ns,dim=Kz.nullspace()
    basis=[[ns[i,j] for i in range(r)] for j in range(dim)]
    assert dim==r-K.rank()
    comps.append((f,e,dim,basis,K))
L=pickle.load(open(f'd_{b}.pkl','rb'));D=[x for x in L if any(x['d'])];Dc=[coord(x['d']) for x in D]
print(f'b={b}  dim H1={r}  ells={ells}  DIFF={len(D)}/{len(L)}  rank span d={rank(Dc) if Dc else 0}')
# projector-free test: component of d along each piece = d * (product of the other factors' powers) != 0
for i,(f,e,dim,basis,K) in enumerate(comps):
    Q=I
    for j,(f2,e2,_,_,K2) in enumerate(comps):
        if j!=i:Q=Q*K2
    # Q kills all other components, invertible on comp i
    hits=sum(1 for c in Dc if not all(x==0 for x in (flint.fmpq_mat([c])*Q).entries()))
    prj=[ [x for x in (flint.fmpq_mat([c])*Q).entries()] for c in Dc]
    rk=rank(prj) if prj else 0
    bm=flint.fmpq_mat(basis)
    def tr(Mx):
        # trace of Mx restricted to the component (basis rows v_j, Mx acts on right)
        img=bm*Mx;S=(bm*bm.transpose()).solve(bm*img.transpose()).transpose();return sum(S[k,k] for k in range(dim))
    aps={l:tr(Ts[l])/dim for l in ells}
    # old test: level b form? we print a_l (average) and Fricke/eps traces
    print(f'  factor deg {f.degree()} (power {e}) dim {dim}: tr T/dim {aps}  trW={tr(Wm)} trEps={tr(E)} | d with nonzero component: {hits}/{len(Dc)}  rank {rk}')
    print('      poly',f)
