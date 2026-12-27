"""From the program to the Lean statement `weight_eq` : for a blocked pair, build an explicit weight s and check
 (1) s(xS) = -s(x), (2) sum of s along every cycle of T = 0, (3) different sums for g and for h read backwards.
Integers only. usage: python3 weights.py results.txt LIMIT      (all blocked pairs with p < LIMIT, both orientations)"""
import sys
from math import gcd
from collections import deque
mm=lambda x,y:(x[0]*y[0]+x[1]*y[2],x[0]*y[1]+x[1]*y[3],x[2]*y[0]+x[3]*y[2],x[2]*y[1]+x[3]*y[3])
def hnf(a,b,c,d):
    while c:k=a//c;a,b,c,d=c,d,a-k*c,b-k*d
    if a<0:a,b=-a,-b
    d=abs(d);return a,b%d,d
def word(x):                      # x = +- T^w0 S T^w1 S ... T^last
    a,b,c,d=x;w=[]
    while c:k=a//c;w.append(k);a,b=a-k*c,b-k*d;a,b,c,d=c,d,-a,-b
    return w+[a*b]
def certify(p,q1,q2):
    d=pow(-q1,-1,p);g=(-q1,(-q1*d-1)//p,p,d);d2=d+q2-q1;h=(-q2,(-q2*d2-1)//p,p,d2);ht=(h[3],h[1],h[2],h[0])
    n,b=q1-q2,p;r=gcd(n,b);n//=r;b//=r
    # Rel t 1 g h with t = n/b
    assert h[0]*b==g[0]*b+n*g[2] and h[3]*b==g[3]*b-n*g[2] and h[1]*b*b==g[1]*b*b+n*b*(g[3]-g[0])-n*n*g[2]
    num={hnf(b,n,0,b):0};L=[hnf(b,n,0,b)];S=[];T=[];i=0
    def get(k):
        if k not in num:num[k]=len(L);L.append(k)
        return num[k]
    while i<len(L):
        a,B,D=L[i];S.append(get(hnf(B,-a,D,0)));T.append(get(hnf(a,a+B,0,D)));i+=1
    m=len(L);F=[-1]*m;nf=0;faces=[]
    for i in range(m):
        if F[i]<0:
            x=i;c=[]
            while F[x]<0:F[x]=nf;c.append(x);x=T[x]
            faces.append(c);nf+=1
    Ti=[0]*m
    for i,j in enumerate(T):Ti[j]=i
    def steps(x):                 # list of (class, sign): what each step counts
        out=[];c=0;w=word(x)
        for j,k in enumerate(w):
            for _ in range(abs(k)):
                if k>0:out.append((c,1));c=T[c]
                else:c=Ti[c];out.append((c,-1))
            if j<len(w)-1:out.append((c,1));c=S[c]
        assert c==0;return out
    sg,sh=steps(g),steps(ht);f=[0]*m
    for x,e in sg:f[x]+=e
    for x,e in sh:f[x]-=e
    # potential on the faces, with the edge that reached each face; a contradiction closes a loop of faces
    N=[None]*nf;par=[None]*nf;N[0]=0;dq=deque([0]);bad=None
    while dq and bad is None:
        A=dq.popleft()
        for x in faces[A]:
            y=S[x]
            if y==x:continue
            v=N[A]-(f[x]-f[y]);B=F[y]
            if N[B] is None:N[B]=v;par[B]=x;dq.append(B)
            elif N[B]!=v:bad=x;break
    if bad is None:return None
    s=[0]*m
    def cross(x,e):s[x]+=e;s[S[x]]-=e           # the loop leaves the face of x and enters the face of xS
    cross(bad,1)
    for start,e in((F[bad],1),(F[S[bad]],-1)):
        A=start
        while par[A] is not None:cross(par[A],e);A=F[par[A]]
    # checks
    assert all(s[S[x]]==-s[x] for x in range(m)),'antisymmetry'
    assert all(sum(s[x] for x in c)==0 for c in faces),'faces'
    a,b_=sum(e*s[x] for x,e in sg),sum(e*s[x] for x,e in sh);assert a!=b_,'same sums'
    return m,sum(1 for v in s if v),a,b_
def main():
    n=0
    for l in open(sys.argv[1]):
        a,b=l.split('|');p,q1,q2=map(int,a.split());o=b.split()
        if p>=int(sys.argv[2]) or len(o)!=2 or not all(x.endswith('DIFF') for x in o):continue
        R=[certify(p,q1%p,q) for q in(q2%p,pow(q2,-1,p))]
        if None in R:sys.exit(f'ERROR {p} {q1} {q2}')
        n+=1
        if n<=3:print(p,q1,q2,'classes, nonzero weights, sum for g, sum for h reversed:',*R)
    print(n,'blocked pairs: an explicit weight was built and checked in both orientations')
main()
