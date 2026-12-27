"""Second program for the 37 pairs at a regular point (N(u0) != 0), l = 17, u0 = 3. Written separately from finer.cpp.
Also: psi(x) = (T^t x T^-t)^tau sends random Schreier generators of Gamma' into Gamma'.
usage: python3 check37.py new37_results.txt constructions.txt.gz"""
import sys,gzip,random
from math import gcd
l,U=17,3;UI=pow(U,-1,l);DE=(U-UI)%l;assert (DE*DE+1)%l!=0;DI=pow(DE,-1,l);RS=(DI,DI,-DI*(DE*DE+1)%l,-DI%l)
mm=lambda x,y:(x[0]*y[0]+x[1]*y[2],x[0]*y[1]+x[1]*y[3],x[2]*y[0]+x[3]*y[2],x[2]*y[1]+x[3]*y[3])
md=lambda x:(x[0]%l,x[1]%l,x[2]%l,x[3]%l);inv=lambda m:(m[3],-m[1],-m[2],m[0]);S=(0,-1,1,0);T=(1,1,0,1)
def word(x):
    a,b,c,d=x;w=[]
    while c:k=a//c;w.append(k);a,b=a-k*c,b-k*d;a,b,c,d=c,d,-a,-b
    return w,a,a*b
def rho(x):
    w,s,last=word(x);r=(1,0,0,1);t=lambda k:(pow(U,k%(l-1),l),0,0,pow(UI,k%(l-1),l))
    for k in w:r=md(mm(md(mm(r,t(k))),RS))
    return md(tuple(s*v for v in mm(r,t(last))))
def norm(k):n=tuple(-v%l for v in k);return min(k,n)
def test(p,q1,q2,gens=0):
    d=pow(-q1,-1,p);g=(-q1,(-q1*d-1)//p,p,d);d2=d+q2-q1;h=(-q2,(-q2*d2-1)//p,p,d2);ht=(h[3],h[1],h[2],h[0])
    n,b=q1-q2,p;c=gcd(n,b);n//=c;b//=c                     # T^t with t = n/b sends g to h
    A,B=rho(g),rho(h);assert A[0]==B[0] and A[3]==B[3]
    if A[1] and B[1]:ka=B[1]*pow(A[1],-1,l)%l
    elif A[2] and B[2]:ka=A[2]*pow(B[2],-1,l)%l      # b vanishes at u0: use the lower left entries
    else:return None
    ki=pow(ka,-1,l)
    def phi(x):
        a,B_,c,e=x
        if c%b:return None
        N=b*b*B_+n*b*(e-a)-n*n*c
        return None if N%(b*b) else (a+n*c//b,N//(b*b),c,e-n*c//b)
    def member(x):
        y=phi(x)
        if y is None:return False
        X,Y=rho(x),rho(y);Z=(X[0],X[1]*ka%l,X[2]*ki%l,X[3]);return norm(Y)==norm(Z)
    assert phi(g)==h and member(g) and member(ht) and member(T)
    # cosets of Gamma_t, by direct membership
    base=[(1,0,0,1)];st=[];i=0;ok=lambda x:phi(x) is not None
    def find(x):
        for j,r in enumerate(base):
            if ok(mm(x,inv(r))):return j
        base.append(x);return len(base)-1
    while i<len(base):
        row=[]
        for w in(S,T):
            x=mm(base[i],w);j=find(x);ga=mm(x,inv(base[j]));row.append((j,inv(rho(ga)),rho(phi(ga))))
        st.append(row);i+=1
    num={(0,norm((1,0,0,ka))):0};L=[(0,(1,0,0,ka))];s_=[];t_=[];rep=[(1,0,0,1)] if gens else None;i=0
    while i<len(L):
        j,K=L[i]
        for w,out in((0,s_),(1,t_)):
            j2,a,c=st[j][w];K2=md(mm(md(mm(a,K)),c));k=(j2,norm(K2))
            if k not in num:
                num[k]=len(L);L.append((j2,K2))
                if gens:rep.append(mm(rep[i],(S,T)[w]))
            out.append(num[k])
        i+=1
    m=len(L);bad=0
    if gens:
        for _ in range(gens):
            i=random.randrange(m);w=random.randrange(2);j=(s_,t_)[w][i];x=mm(mm(rep[i],(S,T)[w]),inv(rep[j]))
            assert member(x);y=phi(x);bad+=not member((y[3],y[1],y[2],y[0]))
    ti=[0]*m
    for i,j in enumerate(t_):ti[j]=i
    f=[0]*m
    for x,e in((g,1),(ht,-1)):
        w,s,last=word(x);c=0
        for j,k in enumerate(w+[last]):
            for _ in range(abs(k)):
                if k>0:f[c]+=e;c=t_[c]
                else:c=ti[c];f[c]-=e
            if j<len(w):f[c]+=e;c=s_[c]
        assert c==0
    par=list(range(m));off=[0]*m
    def root(x):
        o=0
        while par[x]!=x:o+=off[x];x=par[x]
        return x,o
    def join(x,y,d):
        (a,o),(b_,q)=root(x),root(y)
        if a==b_:return o-q==d
        par[a]=b_;off[a]=d+q-o;return True
    good=True
    for x in range(m):good&=join(x,t_[x],0)
    for x in range(m):
        if s_[x]!=x and not join(x,s_[x],f[x]-f[s_[x]]):good=False;break
    return m,'same' if good else 'different',bad
def main():
    random.seed(6);n=ok=0;bt=0
    P=[]
    for l_ in open(sys.argv[1]):
        a,b=l_.split('|');p,q1,q2=map(int,a.split());o=b.split();qi=pow(q2,-1,p)
        Q=[q2,qi] if gcd(p,q2-q1)>=gcd(p,qi-q1) else [qi,q2]
        for q,y in zip(Q,o):
            if y.startswith('D17'):P.append((p,q1,q,'different',int(y.split(',')[2])))
    assert len(P)==37;C=[]
    for l_ in gzip.open(sys.argv[2],'rt'):          # controls: pairs built from ONE brick (no flip): must be 'same'
        f=l_.split(' ',5);p,q1,q2=int(f[0]),int(f[1]),int(f[2])
        if p<4000 and f[4]=='0':
            qs=[q2%p,pow(q2,-1,p)]
            if min(p//gcd(p,q-q1) for q in qs)==9:C.append((p,q1%p,[q for q in qs if p//gcd(p,q-q1)==9][0],None,None))
    for p,q1,q,e,size in P+random.sample(C,min(10,len(C))):
        r=test(p,q1,q,200)
        if r is None:continue
        n+=1;bt+=r[2];g=(r[1]=='same') if e is None else (r[1]==e and r[0]==size);ok+=g;print(p,q1,q,r[0],r[1],'control' if e is None else 'expected different','psi failures',r[2],'' if g else '***',flush=True)
    print(n,'cases, agreement',ok,', psi failures',bt);sys.exit(0 if ok==n and bt==0 and n==47 else 1)
if __name__=='__main__':main()
