"""Features of each world computed from the parent fraction(s) and from the intrinsic probe (elements of G_kappa
with c<=C, found by probe.cpp WITHOUT the census). NO labels are read here. Output features.pkl."""
import pickle,sys
from math import gcd
from collections import defaultdict
from lib import X0,rank
from sympy import isprime,factorint
U=pickle.load(open('units.pkl','rb'))
TH=(500,1000,2000)
el=defaultdict(list)
for l in open('probe_2000.txt'):
    b,n,k,c,a,nr=map(int,l.split());el[(b,n,k)].append((c,a,nr))
def neg(c,q):
    o=[]
    while q:k=-(-c//q);o.append(k);c,q=q,k*q-c
    return o
def order(k,b):
    if gcd(k,b)>1:return 0
    o,x=1,k%b
    while x!=1%b:x=x*k%b;o+=1
    return o
F={};models={}
for K,u in sorted(U.items()):
    b,n,_=K
    if b%2==0:continue
    c0,q0=min(u['parents']);fr=dict(b=b,n=n,cmin=c0,q=q0,proper=(c0==b),prime=isprime(b),nparents=len(u['parents']),
       cf=neg(c0,q0),cfm=neg(c0,c0-q0),cflen=min(len(neg(c0,q0)),len(neg(c0,c0-q0))),
       q2m=(q0*q0)%c0,amph=((q0*q0+1)%c0==0),pal=((q0*q0-1)%c0==0),ordq=order(q0,c0),
       c_mod={m:c0%m for m in (3,4,5,8,12)},b_mod={m:b%m for m in (3,4,5,8,12)})
    if b not in models:models[b]=X0(b*b)
    M=models[b];fr['genus']=M.g;fr['cusps']=M.nf
    E=sorted(el.get(K,[]));G=[];D=[];Cs=[]
    for c,a,nr in E:
        dl=pow(a,-1,c);be=(a*dl-1)//c;m=c//b
        num=nr*(dl-a)-nr*nr*m;assert num%b==0
        h=(a+nr*m,be+num//b,c,dl-nr*m);ht=(h[3],h[1],h[2],h[0])
        P=M.id(b,nr);f=[0]*M.m;assert M.walk((a,be,c,dl),P,f,1)==P;g=M.coords(f)
        f2=[0]*M.m;assert M.walk(ht,P,f2,-1)==P;f=[x+y for x,y in zip(f,f2)];d=M.coords(f)
        G.append(g);D.append(d);Cs.append(c)
    for C in TH:
        Gs=[g for g,c in zip(G,Cs) if c<=C];Ds=[d for d,c in zip(D,Cs) if c<=C and any(d)]
        fr[f'nel{C}']=len(Gs);fr[f'rimg{C}']=rank(Gs) if Gs else 0;fr[f'rplus{C}']=rank(Ds) if Ds else 0;fr[f'nsep{C}']=len(Ds)
        fr[f'nelodd{C}']=sum(1 for c in Cs if c<=C and c%2)
    F[K]=fr
    print(f"{c0}/{q0} b={b} n={n} pr={int(fr['proper'])} cf={fr['cf']} g={M.g} | "+' '.join(f"C{C}:el{fr[f'nel{C}']} img{fr[f'rimg{C}']} V+{fr[f'rplus{C}']}" for C in TH),flush=True)
pickle.dump(F,open('features.pkl','wb'))
