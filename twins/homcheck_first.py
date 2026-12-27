"""First program for the homology test (written before homcheck.py, by another agent; prime 32749)."""
import sys,numpy as np
from fractions import Fraction as F
Q=32749
def mm(x,y):a,b,c,d=x;e,f,g,h=y;return(a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def inv(x):a,b,c,d=x;return(d,-b,-c,a)
def cos(t,D):
    b=t.denominator;aa=t.numerator
    def inG(x):
        a,_,c,d=x
        if c%b or c%D:return False
        return (d-a-aa*(c//b))%b==0
    # Gamma_t subset SL2(Z), -1 inside since conditions linear
    N=b*b*D
    reps=[(1,0,0,1)];S=[];T=[];
    bk={}
    def key(x):
        # weak invariant: lower row mod b up to units -> gcds
        from math import gcd
        return gcd(x[2],b),gcd(x[2],D)
    bk.setdefault(key(reps[0]),[]).append(0)
    def find(x):
        k=key(x)
        for i in bk.get(k,[]):
            if inG(mm(x,inv(reps[i]))):return i
        reps.append(tuple(v%N if 0 else v for v in x));bk.setdefault(k,[]).append(len(reps)-1);return len(reps)-1
    i=0
    while i<len(reps):
        S.append(find(mm(reps[i],(0,-1,1,0))));T.append(find(mm(reps[i],(1,1,0,1))));i+=1
    return S,T
def test(t,g,D=1):
    S,T=cos(t,D);n=len(S);Ti=[0]*n
    for i,x in enumerate(T):Ti[x]=i
    a,b,c,d=g;h=mm(mm((t.denominator,t.numerator,0,t.denominator),g),(t.denominator,-t.numerator,0,t.denominator));q=t.denominator**2
    assert all(x%q==0 for x in h);h=[x//q for x in h];ht=(h[3],h[1],h[2],h[0])
    def loop(x):
        v=np.zeros(2*n,dtype=np.int64);p=0;a,b,c,d=x
        def tt(k):
            nonlocal p
            for _ in range(abs(k)):
                if k>0:v[n+p]+=1;p=T[p]
                else:p=Ti[p];v[n+p]-=1
        while c:
            k=a//c;tt(k);a-=k*c;b-=k*d;v[p]+=1;p=S[p];a,b,c,d=c,d,-a,-b
        tt(b if a>0 else -b);assert p==0;return v
    rel=[]
    for i in range(n):
        v=np.zeros(2*n,dtype=np.int64);v[i]+=1;v[S[i]]+=1;rel.append(v)
        v=np.zeros(2*n,dtype=np.int64);p=i
        for _ in range(3):v[p]+=1;p=S[p];v[n+p]+=1;p=T[p]
        assert p==i;rel.append(v)
    seen=set();cusps=0
    for i in range(n):
        if i in seen:continue
        v=np.zeros(2*n,dtype=np.int64);p=i;cusps+=1
        while p not in seen:seen.add(p);v[n+p]+=1;p=T[p]
        rel.append(v)
    w=loop(g)-loop(ht);M=np.array(rel)%Q;w=w%Q;r=0
    for c in range(2*n):
        nz=np.nonzero(M[r:,c])[0]
        if len(nz)==0:continue
        j=r+nz[0]
        if j!=r:M[[r,j]]=M[[j,r]]
        M[r]=M[r]*pow(int(M[r,c]),-1,Q)%Q
        rows=r+1+np.nonzero(M[r+1:,c])[0]
        M[rows]=(M[rows]-np.outer(M[rows,c],M[r]))%Q
        if w[c]:w=(w-w[c]*M[r])%Q
        r+=1
        if r==len(M):break
    return n,cusps,(2*n-(n-1)-r)//2,bool(w.any())
if __name__=='__main__':
    for p,a,a2 in ((135,53,62),(943,173,255),(943,173,196)):
        s=pow(a,-1,p);t=F(a2-a,p);print(p,a,a2,'t=',t,'index,cusps,genus,different:',test(t,(a,(a*s-1)//p,p,s)))
