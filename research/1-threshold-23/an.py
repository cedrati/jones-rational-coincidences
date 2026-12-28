from math import gcd,isqrt
from collections import Counter,defaultdict
def fac(n):
    f=[];d=2
    while d*d<=n:
        while n%d==0:f.append(d);n//=d
        d+=1
    return f+([n] if n>1 else [])
B=[];A=[]
for l in open('/home/claude/note40_brouillon/finer_results.txt'):
    a,b=l.split('|');p,q1,q2=map(int,a.split());o=b.split();bl=len(o)==2 and not o[1].startswith('same') and o[1]!='-'
    m=p//gcd(p,q2-q1);n=p//gcd(p,q1*q2-1);t=(p,min(m,n),max(m,n),q1,q2);A.append(t)
    if bl:B.append(t)
print(len(B),'blocked;  p = m*n exactly:',sum(p==m*n for p,m,n,*_ in B),' gcd(m,n)=1:',sum(gcd(m,n)==1 for p,m,n,*_ in B))
print('all: p=m*n:',sum(p==m*n for p,m,n,*_ in A),'of',len(A))
cm=Counter(m for p,m,n,*_ in B);print('smaller factor m in blocked:',sorted(cm.items())[:40])
cs=Counter(x for p,m,n,*_ in B for x in(m,n));ca=Counter(x for p,m,n,*_ in A for x in(m,n))
print('value: blocked/all, small values');print([(k,cs[k],ca[k]) for k in sorted(ca) if k<=61])
nf=Counter(len(set(fac(p))) for p,*_ in B);print('distinct primes of p, blocked:',nf,' all:',Counter(len(set(fac(p))) for p,*_ in A))
sp=[(p,m,n) for p,m,n,*_ in B if len(fac(p))==2];print('p product of two primes:',len(sp),sp[:40])
al=[(p,m,n) for p,m,n,*_ in A if len(fac(p))==2 and m!=n and m>1];print('all twins with p product of two different primes:',len(al),'blocked among them:',len(sp)); s=set(sp);print('not blocked:',[x for x in al if x not in s][:30])
print('=====')
from collections import defaultdict
T=defaultdict(lambda:[0,0])
for p,m,n in al:T[m][0]+=1;T[m][1]+=(p,m,n) in s
print('two primes: smaller prime -> twins, blocked');print({k:tuple(v) for k,v in sorted(T.items())})
big=[x for x in al if x[1]>=23];print('both primes >=23:',len(big),'blocked',sum(x in s for x in big),'not blocked:',[x for x in big if x not in s])
small=[x for x in al if x[1]<23 and x in s];print('smaller prime <23 but blocked:',small)
P=[q for q in range(3,60) if len(fac(q))==1]
tw={(p) for p,m,n in al}
print('products of two primes >=23 below 1500 : twins?',[(a*b,a,b,'TWINS' if a*b in tw else 'none') for a in P for b in P if 23<=a<b and a*b<1500])
# same for prime powers / general m,n coprime with p=mn
G=defaultdict(lambda:[0,0]);bs={(p,m,n,a,b) for p,m,n,a,b in B}
for t in A:
    p,m,n,a,b=t
    if p==m*n and gcd(m,n)==1:G[m][0]+=1;G[m][1]+=t in bs
print('p=mn coprime: smaller factor -> twins, blocked');print({k:tuple(v) for k,v in sorted(G.items()) if k<70})
