import sys
src=open('kap.py').read().replace("sm.txt","sm200.txt").replace("if b>70:continue","if b>200:continue")
exec(src[:src.index("R=defaultdict")])
from sympy import factorint
def key(G,H):
    p=G[2];n,b=H[0]-G[0],p;g=gcd(n,b);n//=g;b//=g
    if b==1:return None
    A,B=al(G),al(H)
    if A[1:]!=B[1:] or A[0]==0:return None
    k=B[0]*pow(A[0],-1,P)%P;j=n//b;k=k*pow(UI,(2*j)%(P-1),P)%P;n%=b
    n2=(-n)%b;k2=pow(k,-1,P)*pow(U,2,P)%P
    if n2<n:n,k=n2,k2
    return b,n,k
def pos(c,q):
    o=[]
    while q:o.append(c//q);c,q=q,c%q
    return o
def neg(c,q):
    o=[]
    while q:k=-(-c//q);o.append(k);c,q=q,k*q-c
    return o
own={}
for c in range(3,201):
    for q in range(1,c):
        if gcd(c,q)>1:continue
        d=pow(-q,-1,c);x=(-q,(-q*d-1)//c,c,d);K=key(x,(d,x[1],c,-q))
        if K and K[0]==c:own.setdefault(K,(c,q))
fam=defaultdict(list)
for l in open('sm200.txt'):
    a,o=l.split('|');p,q1,q2=map(int,a.split());q1%=p;q2%=p;o=o.split()
    qi=pow(q2,-1,p);Q=[q2,qi] if gcd(abs(q2-q1),p)>=gcd(abs(qi-q1),p) else [qi,q2];i=0
    for q in Q:
        b=p//gcd(p,q-q1)
        if b==1:i+=1;continue
        if b>200:continue
        tok=o[i];i+=1
        d=pow(-q1,-1,p);G=(-q1,(-q1*d-1)//p,p,d);d2=d+q-q1;H=(-q,(-q*d2-1)//p,p,d2)
        fam[key(G,H)].append((p,'DIFF' in tok,q1,q))
sp=[(own[K],K[1],fam[K]) for K in own if any(t[1] for t in fam.get(K,[]))];sp.sort()
print('own parents det<=200:',len(own),' special:',len(sp))
for (c,q),n,L in sp:
    f=min(t[0] for t in L if t[1]);print(f'{c}/{q}',''if len(factorint(c))>1 or max(factorint(c).values())>1 else 'prime','n=%d'%n,'neg cf',neg(c,q),neg(c,c-q),'first blocked',f,'=%d*%g'%(c,f/c),'counts',sum(not t[1] for t in L),sum(t[1] for t in L))
import pickle;pickle.dump((own,dict(fam)),open('S.pkl','wb'))
