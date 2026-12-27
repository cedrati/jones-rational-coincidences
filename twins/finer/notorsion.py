"""H = Gamma_t^ab / <elements of trace 0,+-1,+-2> : dimension of Hom(H, F_l) for l = 2,3,5,7 and a large prime.
The same value 2g for every l means: no l-torsion. Relations at elliptic points are imposed explicitly."""
import numpy as np,homcheck_first as H
from fractions import Fraction as F
def dim(t,Q):
    S,T=H.cos(t,1);n=len(S);rel=[]
    for i in range(n):
        v=np.zeros(2*n,dtype=np.int64);v[i]+=1
        if S[i]!=i:v[S[i]]+=1                       # fixed by S: the elliptic element itself is killed
        rel.append(v)
        v=np.zeros(2*n,dtype=np.int64);p=i;j=T[S[i]]
        for _ in range(1 if j==i else 3):v[p]+=1;p=S[p];v[n+p]+=1;p=T[p]
        rel.append(v)
    seen=set();cu=0
    for i in range(n):
        if i in seen:continue
        v=np.zeros(2*n,dtype=np.int64);p=i;cu+=1
        while p not in seen:seen.add(p);v[n+p]+=1;p=T[p]
        rel.append(v)
    e2=sum(S[i]==i for i in range(n));e3=sum(T[S[i]]==i for i in range(n))
    g2=F(n,6)-F(e2,2)-F(2*e3,3)-cu+2
    M=np.array(rel)%Q;r=0
    for c in range(2*n):
        nz=np.nonzero(M[r:,c])[0]
        if not len(nz):continue
        j=r+nz[0];M[[r,j]]=M[[j,r]];M[r]=M[r]*pow(int(M[r,c]),-1,Q)%Q
        w=r+1+np.nonzero(M[r+1:,c])[0];M[w]=(M[w]-np.outer(M[w,c],M[r]))%Q;r+=1
        if r==len(M):break
    return 2*n-(n-1)-r,g2,n,e2,e3
for t in ('1/3','1/5','2/5','1/7','2/7','1/9','2/9','1/11','1/13','2/13','1/15','2/15','4/15','1/17','1/19','2/21','1/23','2/23','1/25'):
    r=[dim(F(t),q) for q in (2,3,5,7,32749)];g2=r[0][1]
    print('t =',t,' index',r[0][2],' elliptic points',r[0][3:],' 2g =',g2,' dimensions mod 2,3,5,7,32749:',[x[0] for x in r],'OK' if all(x[0]==g2 for x in r) else '*** TORSION')
