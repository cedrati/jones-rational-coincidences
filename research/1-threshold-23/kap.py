from math import gcd
from collections import defaultdict,Counter
import re,pickle
P=(1<<61)-1;U=1234567890123457;UI=pow(U,-1,P);DE=(U-UI)%P
def al(l):  # l: matrix (a,b,c,d) -> al of rep, rep with S=(0,-1;1,0), T=(u,1;0,1/u); word by Euclid
    a,b,c,d=l;w=[]
    while c:k=a//c;w.append(k);a,b=a-k*c,b-k*d;a,b,c,d=c,d,-a,-b
    s=a;last=a*b;x=(1,0,0,1)
    def T(x,k):
        p=pow(U,k%(P-1),P);q=pow(UI,k%(P-1),P);m=(p-q)*DI%P
        return (x[0]*p%P,(x[0]*m+x[1]*q)%P,x[2]*p%P,(x[2]*m+x[3]*q)%P)
    for k in w:
        x=T(x,k);x=(x[1],-x[0]%P,x[3],-x[2]%P)
    x=T(x,last)
    return s*(DE*DE*x[1]+DE*(x[3]-x[0])-x[2])%P, s*(x[0]+x[2]*DI)%P,s*(x[3]-x[2]*DI)%P
DI=pow(DE,-1,P)
R=defaultdict(Counter);EX={}
for l in open('sm.txt'):
    a,o=l.split('|');p,q1,q2=map(int,a.split());q1%=p;q2%=p;o=o.split();oi=0
    # order of the orientations in the output
    qi=pow(q2,-1,p);fo=0 if gcd(abs(q2-q1),p)>=gcd(abs(qi-q1),p) else 1
    Q=[q2,qi] if fo==0 else [qi,q2]
    i=0
    for q in Q:
        n,b=-(q-q1),p;g=gcd(n,b);n//=g;b//=g
        if b==1:i+=1;continue
        if b>70:continue
        tok=o[i];i+=1;m=re.match(r'(\d+),(\d+):(\w+)',tok);assert int(m[1])==b and int(m[2])==n%b,(l,b,n)
        d=pow(-q1,-1,p);G=(-q1,(-q1*d-1)//p,p,d);d2=d+q-q1;H=(-q,(-q*d2-1)//p,p,d2)
        A,B=al(G),al(H);assert A[1:]==B[1:]
        k=B[0]*pow(A[0],-1,P)%P
        # t = n/b ; reduce t to [0,1): t -> t-j  means h -> T^-j h T^j, b -> b u^(-2j)
        j=n//b;k=k*pow(UI,(2*j)%(P-1),P)%P;n%=b
        # exchange g <-> h : t -> -t, kappa -> 1/kappa
        n2=(-n)%b;k2=pow(k,-1,P)*pow(U,2,P)%P if n else 0
        if n2<n:n,k=n2,k2
        R[b,n,k][m[3]]+=1;EX.setdefault((b,n,k,m[3]),(p,q1,q))
pickle.dump((dict(R),EX),open('R.pkl','wb'))
print('distinct kappa:',len(R),' only same:',sum('DIFF' not in v for v in R.values()),' only DIFF:',sum('same' not in v for v in R.values()),' mixed:',sum(len(v)==2 for v in R.values()))
for b in (3,5,7,9,11,13,15,17,19,21,23,25,29,31,37,41):
    ks=[(k,v) for k,v in R.items() if k[0]==b];ks.sort(key=lambda t:-sum(t[1].values()))
    print(b,'kappas:',len(ks),'| largest:',[(k[1],dict(v)) for k,v in ks[:5]])
