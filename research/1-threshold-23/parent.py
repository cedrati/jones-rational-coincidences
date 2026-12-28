import pickle,sys
src=open('kap.py').read();exec(src[:src.index("R=defaultdict")])
R,EX=pickle.load(open('R.pkl','rb'))
def key(G,H):
    p=G[2];n,b=H[0]-G[0],p;g=gcd(n,b);n//=g;b//=g
    if b==1:return None
    A,B=al(G),al(H)
    if A[1:]!=B[1:] or A[0]==0:return None
    k=B[0]*pow(A[0],-1,P)%P;j=n//b;k=k*pow(UI,(2*j)%(P-1),P)%P;n%=b
    n2=(-n)%b;k2=pow(k,-1,P)*pow(U,2,P)%P
    if n2<n:n,k=n2,k2
    return b,n,k
# parents: the pair (x, x reversed) for every fraction c/q
par={}
for c in range(3,400):
    for q in range(1,c):
        if gcd(c,q)>1:continue
        d=pow(-q,-1,c);x=(-q,(-q*d-1)//c,c,d);y=(d,x[1],c,-q);K=key(x,y)
        if K and K[0]<=70:par.setdefault(K,(c,q))
print('parent kappas found',len(par))
tot=sum(sum(v.values()) for v in R.values());hit=sum(sum(v.values()) for k,v in R.items() if k in par)
print('orientations whose kappa has a small parent knot (det<400):',hit,'of',tot,' kappas',sum(k in par for k in R),'of',len(R))
for b in (3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,37,41):
    L=[(k,v) for k,v in R.items() if k[0]==b];L.sort(key=lambda t:-sum(t[1].values()))
    print(b,'  '.join(f"{par.get(k,('?','?'))[0]}/{par.get(k,('?','?'))[1]}:{v['same']}+{v['DIFF']}" for k,v in L[:9]))
D=[(k,v) for k,v in R.items() if v['DIFF']];D.sort(key=lambda t:-t[1]['DIFF'])
print('families with most blocked:');[print(k[0],k[1],'parent',par.get(k),dict(v),'smallest blocked',EX[(*k,'DIFF')]) for k,v in D[:14]]
print('-----')
def mats(p,q1,q):
    d=pow(-q1,-1,p);G=(-q1,(-q1*d-1)//p,p,d);d2=d+q-q1;return G,(-q,(-q*d2-1)//p,p,d2)
for q in(196,255):
    K=key(*mats(943,173,q));print('943 world',K[:2],'parent',par.get(K),dict(R[K]))
K23=key(*mats(943,173,255));fam=[]
for l in open('sm.txt'):
    a,o=l.split('|');p,q1,q2=map(int,a.split());q1%=p;q2%=p
    if p>1500:break
    for q in(q2,pow(q2,-1,p)):
        if q==q1:continue
        K=key(*mats(p,q1,q))
        if K==K23:
            n,b=-(q-q1),p;g=gcd(n,b);fam.append((p,q1,q,'x'.join(map(str,__import__('sympy').factorint(p).items()))))
print('world of 23/4, p<1500:',fam)
from collections import Counter
for b in (17,19,23,29,31,37,41,43,47,53,59,61):
    ps=[(k,par[k]) for k in par if k[0]==b and par[k][0]==b]
    print(b,'own knots:',[(f'{b}/{x[1]}',R[k]['same'],R[k]['DIFF']) if k in R else (f'{b}/{x[1]}',0,0) for k,x in sorted(ps,key=lambda t:t[1][1])])
