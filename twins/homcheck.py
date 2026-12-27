"""Independent check: is [g]=[h^tau] in H1 of the compactified curve of Gamma_t = G n T^-t G T^t (mod a prime L)?
Cocycle unknowns: one per (coset, S) and (coset, T); relations: S^2, (ST)^3, every T-cycle. """
import sys
from fractions import Fraction as Fr
import numpy as np
L=10007
mm=lambda x,y:(x[0]*y[0]+x[1]*y[2],x[0]*y[1]+x[1]*y[3],x[2]*y[0]+x[3]*y[2],x[2]*y[1]+x[3]*y[3])
S=(0,-1,1,0);T=(1,1,0,1);inv=lambda m:(m[3],-m[1],-m[2],m[0])
def run(p,q,q2):
    # g=(-q,*,p,d), h=(-q2,*,p,d2) with the same trace after a right twist of h ; t=(a(h)-a(g))/p
    d=pow(-q,-1,p);g=(-q,(-q*d-1)//p,p,d)
    d2=d+q2-q;assert (-q2*d2-1)%p==0;h=(-q2,(-q2*d2-1)//p,p,d2)
    t=Fr(h[0]-g[0],p);n,N=t.numerator,t.denominator
    def inG(x):   # x in Gamma_t : T^t x T^-t integral
        a,b,c,d_=x;return (c*n)%N==0 and Fr(b)+t*(d_-a)-t*t*c==int(Fr(b)+t*(d_-a)-t*t*c)
    assert inG(g);ht=(h[3],h[1],h[2],h[0]);assert inG(ht)
    reps=[(1,0,0,1)];nxt={}
    # cosets Gamma\G ; bucket by invariant to keep the search quick
    i=0
    def find(x):
        for j,r in enumerate(reps):
            if inG(mm(x,inv(r))):return j
        reps.append(x);return len(reps)-1
    while i<len(reps):
        for k,s in enumerate((S,T)):nxt[i,k]=find(mm(reps[i],s))
        i+=1
    m=len(reps);rows=[]
    def path(start,w):
        v=np.zeros(2*m,dtype=np.int64);x=start
        for k in w:v[2*x+k]+=1;x=nxt[x,k]
        return v,x
    for x in range(m):
        for w in ((0,0),(0,1)*3):
            v,e=path(x,w);assert e==x;rows.append(v)
    seen=set()
    for x in range(m):
        if x in seen:continue
        y=x;v=np.zeros(2*m,dtype=np.int64)
        while True:
            seen.add(y);v[2*y+1]+=1;y=nxt[y,1]
            if y==x:break
        rows.append(v)
    def val(x):   # sum of the cocycle along the word of x, starting from the base coset
        a,b,c,d_=x;v=np.zeros(2*m,dtype=np.int64);cur=0
        def Tn(k):
            nonlocal cur
            for _ in range(abs(k)):
                if k>0:v[2*cur+1]+=1;cur=nxt[cur,1]
                else:
                    prv=next(j for j in Tinv[cur]);v[2*prv+1]-=1;cur=prv
        def Sm():
            nonlocal cur
            v[2*cur]+=1;cur=nxt[cur,0]
        while c:
            k=a//c;Tn(k);a,b=a-k*c,b-k*d_;a,b,c,d_=c,d_,-a,-b;Sm()
        Tn(a*b);assert cur==0;return v
    Tinv={}
    for x in range(m):Tinv.setdefault(nxt[x,1],[]).append(x)
    f=(val(g)-val(ht))%L
    A=np.array(rows,dtype=np.int64)%L;r=0
    for c in range(2*m):
        pv=np.nonzero(A[r:,c])[0]
        if len(pv)==0:continue
        k=r+pv[0]
        if k!=r:A[[r,k]]=A[[k,r]]
        A[r]=A[r]*pow(int(A[r,c]),-1,L)%L
        o=np.nonzero(A[r+1:,c])[0]+r+1;nz=np.nonzero(A[r])[0]
        if len(o):A[np.ix_(o,nz)]=(A[np.ix_(o,nz)]-A[o,c][:,None]*A[r,nz])%L
        if f[c]:f=(f-f[c]*A[r])%L
        r+=1
        if r==len(A):break
    # genus again, by Riemann-Hurwitz: 2g-2 = m/6 - e2/2 - 2 e3/3 - cusps
    e2=sum(nxt[x,0]==x for x in range(m));e3=sum(nxt[nxt[x,0],1]==x for x in range(m));cu=len(rows)-2*m
    rh=Fr(m,6)-Fr(e2,2)-Fr(2*e3,3)-cu
    genus2=2*m-r-(m-1)   # cocycles minus coboundaries
    assert genus2==rh+2,'genus'
    print(p,q,q2,'e2,e3,cusps',e2,e3,cu,'t=',t,'index',m,'genus',genus2/2,'same class' if not f.any() else 'DIFFERENT',flush=True)
for a in [(135,53,62),(943,173,255),(943,173,196)]:run(*a)
