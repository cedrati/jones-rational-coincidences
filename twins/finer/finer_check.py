"""Second program for the finer test (l = 13, u0 = 2), written separately from finer.cpp:
cosets are found by testing membership in Gamma' directly; the potential is found by weighted union-find; plain Python.
usage: python3 finer_check.py finer_results.txt"""
import sys,random
from fractions import Fraction as F
from math import gcd
l,U=13,2;UI=pow(U,-1,l);DI=pow(U-UI,-1,l);NN=(pow(U-UI,2,l)+1)%l
mm=lambda x,y:(x[0]*y[0]+x[1]*y[2],x[0]*y[1]+x[1]*y[3],x[2]*y[0]+x[3]*y[2],x[2]*y[1]+x[3]*y[3])
md=lambda x:tuple(v%l for v in x);inv=lambda m:(m[3],-m[1],-m[2],m[0])
S=(0,-1,1,0);T=(1,1,0,1);RS=(DI,DI,-DI*NN%l,-DI%l)
def word(x):
    a,b,c,d=x;w=[]
    while c:
        k=round(F(a,c));w.append(k);a,b=a-k*c,b-k*d;a,b,c,d=c,d,-a,-b
    return w,a,a*b          # x = T^w0 S T^w1 S ... (sign) T^last
def rho(x):
    w,s,last=word(x);r=(1,0,0,1);t=lambda k:(pow(U,k%12,l),0,0,pow(UI,k%12,l))
    for k in w:r=md(mm(md(mm(r,t(k))),RS))
    return md(tuple(s*v for v in mm(r,t(last))))
def test(p,q1,q2):
    d=pow(-q1,-1,p);g=(-q1,(-q1*d-1)//p,p,d);d2=d+q2-q1;h=(-q2,(-q2*d2-1)//p,p,d2);ht=(h[3],h[1],h[2],h[0]);t=F(q1-q2,p)
    A,B=rho(g),rho(h);assert A[0]==B[0] and A[3]==B[3]
    if A[1]==0 or B[1]==0:return None
    ka=B[1]*pow(A[1],-1,l)%l;ki=pow(ka,-1,l)
    def member(x):
        a,b,c,e=x
        if c*t.numerator%t.denominator:return False
        B=b+t*(e-a)-t*t*c
        if B.denominator>1:return False
        y=(int(a+t*c),int(B),c,int(e-t*c));X=rho(x);Y=rho(y);Z=(X[0],X[1]*ka%l,X[2]*ki%l,X[3])
        return Y==Z or Y==md(tuple(-v for v in Z))
    assert member(g) and member(ht) and member(T)
    N=t.denominator;bk={};reps=[]
    def lat(x):                                   # Gamma_t-coset invariant: lattice spanned by the rows of N T^t x
        r=(N*x[0]+t.numerator*x[2],N*x[1]+t.numerator*x[3]);s=(N*x[2],N*x[3])
        while s[0]:k=r[0]//s[0];r,s=s,(r[0]-k*s[0],r[1]-k*s[1])
        m=abs(s[1]);r=r if r[0]>0 else (-r[0],-r[1]);return r[0],r[1]%m,m
    def find(x):
        k=lat(x)
        for i in bk.setdefault(k,[]):
            if member(mm(x,inv(reps[i]))):return i
        reps.append(x);bk[k].append(len(reps)-1);return len(reps)-1
    find((1,0,0,1));s_,t_=[],[];i=0
    while i<len(reps):s_.append(find(mm(reps[i],S)));t_.append(find(mm(reps[i],T)));i+=1
    n=len(reps);ti=[0]*n
    for i,j in enumerate(t_):ti[j]=i
    f=[0]*n
    for x,e in((g,1),(ht,-1)):
        w,s,last=word(x);c=0
        for j,k in enumerate(w+[last]):
            for _ in range(abs(k)):
                if k>0:f[c]+=e;c=t_[c]
                else:c=ti[c];f[c]-=e
            if j<len(w):f[c]+=e;c=s_[c]
        assert c==0
    par=list(range(n));off=[0]*n                   # value(x) = value(root) + off ; T-cycles merged with offset 0
    def root(x):
        o=0
        while par[x]!=x:o+=off[x];x=par[x]
        return x,o
    def join(x,y,d):                               # value(x) - value(y) = d ; False if impossible
        (a,o),(b,q)=root(x),root(y)
        if a==b:return o-q==d
        par[a]=b;off[a]=d+q-o;return True
    ok=all([join(x,t_[x],0) for x in range(n)]) and all([s_[x]==x or join(x,s_[x],f[x]-f[s_[x]]) for x in range(n)])
    return n,('same' if ok else 'different')
def main():
    """orientations are matched by their order in the file: first the one with the smaller denominator p/gcd(p, q-q1)"""
    random.seed(4);A=[];B=[]
    for l_ in open(sys.argv[1]):
        a,b=l_.split('|');p,q1,q2=map(int,a.split());o=b.split();qi=pow(q2,-1,p)
        Q=[q2,qi] if gcd(p,q2-q1)>=gcd(p,qi-q1) else [qi,q2]
        for q,y in zip(Q,o):
            if p//gcd(p,q-q1)>=24:continue
            if y.startswith('D13'):A.append((p,q1,q,int(y.split(',')[2]),'different'))
            elif y.startswith('same') and int(y[4:])>300:B.append((p,q1,q,int(y[4:]),'same'))
    n=ok=0;kinds={}
    for p,q1,q,size,e in random.sample(A,20)+random.sample(B,20)+[x for x in A+B if x[:2]==(12221,2122)]:
        r=test(p,q1,q)
        if r is None:continue
        good=r==(size,e);n+=1;ok+=good;kinds[e]=kinds.get(e,0)+1;print(p,q1,q,'size',r[0],r[1],'' if good else '*** expected %d %s'%(size,e),flush=True)
    print(n,'cases',kinds,'agreement',ok);sys.exit(0 if n>=35 and ok==n else 1)
main()
