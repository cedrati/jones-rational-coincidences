"""Linear algebra on H_1(X0(b^2),Q): basis from Schreier generators, involutions, old/new, position of the d's.
usage: python3 analyse.py b"""
import sys,pickle
from fractions import Fraction as Fr
from math import gcd
from lib import *
import flint
b=int(sys.argv[1]);N=b*b;M=X0(N);G=M.gens()
V=[M.cls(x) for x in G]
# basis of H_1 (inside the weight-coordinate space)
basis=[];B=[]
for v in V:
    if rank(B+[v])>len(B):B.append(v)
r=len(B);print('b',b,'genus',M.g,'rank H1 from generators',r,'(2g =',2*M.g,')');assert r==2*M.g
Bm=flint.fmpq_mat(B)          # r x W
BBt=Bm*Bm.transpose()
def coord(v):
    """coordinates of v (in span B) on the basis B, exact; asserts v in span"""
    c=BBt.solve(Bm*flint.fmpq_mat([[x] for x in v]))
    back=(c.transpose()*Bm)
    assert all(back[0,j]==v[j] for j in range(len(v))),'not in span'
    return [c[i,0] for i in range(r)]
Gc=flint.fmpq_mat([coord(v) for v in V])   # generators in basis coords  (k x r)
def matrix_of(img):
    """linear map on H1 given images (as weight-coords vectors at the target) of the generators; returns r x r' matrix A
    with coords(gamma) * A = image coords."""
    Ic=flint.fmpq_mat(img)
    # solve Gc * A = Ic ; least squares exact via normal equations, then check
    A=(Gc.transpose()*Gc).solve(Gc.transpose()*Ic)
    assert Gc*A==Ic,'not well defined on H1'
    return A
def conj(x,s):
    """s x s^{-1}, s integer matrix with any nonzero det; result must be integral"""
    a,b_,c,d=s;det=a*d-b_*c;si=(d,-b_,-c,a);y=mul(mul(s,x),si)
    assert all(e%det==0 for e in y),('not integral',x,s);return tuple(e//det for e in y)
def inGamma0(x,n):return x[2]%n==0 and x[0]*x[3]-x[1]*x[2]==1
def invol(s,name):
    img=[]
    for x in G:
        y=conj(x,s);assert inGamma0(y,N),(name,x,y);img.append(coord(M.cls(y)))
    A=matrix_of(img)
    I=flint.fmpq_mat(r,r,[1 if i==j else 0 for i in range(r) for j in range(r)])
    assert A*A==I,name+' not an involution'
    plus=(A+I).rank();minus=(A-I).rank()
    return A,plus,minus
eps=(1,0,0,-1);W=(0,-1,N,0)
res={}
for s,name in((eps,'eps'),(W,'Fricke'),(mul(eps,W),'eps*Fricke')):
    A,pl,mi=invol(s,name);res[name]=A;print(f'  {name:12s} dim(+1)={pl} dim(-1)={mi}')
# old/new for prime b (and general: degeneracy maps to level N/l for primes l | N)
def pushdims():
    maps=[]
    for l in sorted({l for l in range(2,N+1) if N%l==0 and all(l%k for k in range(2,l))}):
        Mn=X0(N//l);
        if Mn.g==0:continue
        Gn=Mn.gens();Bn=[]
        for x in Gn:
            v=Mn.cls(x)
            if rank(Bn+[v])>len(Bn):Bn.append(v)
        for dd,s in((1,None),(l,(l,0,0,1))):
            img=[]
            for x in G:
                y=x if s is None else conj(x,s)
                assert inGamma0(y,N//l);img.append(Mn.cls(y))
            Ic=flint.fmpq_mat(img);A=(Gc.transpose()*Gc).solve(Gc.transpose()*Ic);assert Gc*A==Ic
            maps.append((f'level {N//l} d={dd}',A))
    return maps
maps=pushdims()
if maps:
    big=maps[0][1]
    for nm,A in maps[1:]:
        big=flint.fmpq_mat([[*(big[i,j] for j in range(big.ncols())),*(A[i,j] for j in range(A.ncols()))] for i in range(r)])
    newdim=r-big.rank()
else:newdim=r
print('  dim H1 new =',newdim,' old =',r-newdim)
res['old_maps']=maps
# d vectors
L=pickle.load(open(f'd_{b}.pkl','rb'))
D=[x for x in L if any(x['d'])]
Dc=[coord(x['d']) for x in D]
print('  DIFF orientations',len(D),'of',len(L),' rank span d =',rank([list(map(lambda z:z,c)) for c in Dc]) if Dc else 0)
def sub_rank(A,vecs,sign):
    """are all vecs in the (sign) eigenspace of A? count those which are"""
    I=flint.fmpq_mat(r,r,[1 if i==j else 0 for i in range(r) for j in range(r)])
    k=0
    for c in vecs:
        v=flint.fmpq_mat([c]);w=v*A
        if w==v*sign:k+=1
    return k
for name in('eps','Fricke','eps*Fricke'):
    A=res[name];print(f'  d in +1 of {name}: {sub_rank(A,Dc,1)}/{len(Dc)};  in -1: {sub_rank(A,Dc,-1)}/{len(Dc)}')
if maps:
    k=0
    for c in Dc:
        v=flint.fmpq_mat([c])
        if all(all((v*A)[0,j]==0 for j in range(A.ncols())) for _,A in maps):k+=1
    print(f'  d in new part: {k}/{len(Dc)}')
    # projection rank of span d onto old quotient (image under all degeneracy maps)
    if Dc:
        P=flint.fmpq_mat(Dc)*big;print('  rank of images of span d under degeneracy maps:',P.rank())
