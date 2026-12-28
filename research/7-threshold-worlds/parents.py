"""Parent knots b/k: x=( -k, beta ; b, kbar' ) with kbar'=(-k)^{-1} mod b, world n = k + (-k)^{-1} mod b.
D_P = [x] - [h^tau], h = U x U^{-1}, t=n/b  (the obstruction of the trivial pair (b/k, b/k^{-1})).
Then: for every twin orientation of the census with this b, is d in the span of the D_P of its world?
usage: python3 parents.py b..."""
import sys,pickle
from math import gcd
from lib import *
import flint
def parent(b,k,M):
    d=pow(-k,-1,b);x=(-k,(-k*d-1)//b,b,d);n=(d+k)%b
    # same construction as obstruction.cpp with p=b, q1=k, q=k-n (so that n=-(q-q1))
    q=k-n;d2=d+q-k;assert (-q*d2-1)%b==0
    h=(-q,(-q*d2-1)//b,b,d2);ht=(h[3],h[1],h[2],h[0])
    P=M.id(b,n);f=[0]*M.m
    assert M.walk(x,P,f,1)==P and M.walk(ht,P,f,-1)==P
    return n,M.coords(f)
for b in map(int,sys.argv[1:]):
    M=X0(b*b);worlds={}
    for k in range(1,b):
        if gcd(k,b)!=1:continue
        if (k+pow(-k,-1,b))%b==0:continue
        n,D=parent(b,k,M);worlds.setdefault(n,[]).append((k,D))
    try:L=pickle.load(open(f'd_{b}.pkl','rb'))
    except FileNotFoundError:L=[]
    print(f'b={b} genus={M.g}')
    for n in sorted(worlds):
        ks=[k for k,_ in worlds[n]];Ds=[D for _,D in worlds[n] if any(D)]
        S=[x for x in L if x['n']==n];Dd=[x['d'] for x in S if any(x['d'])]
        rP=rank(Ds) if Ds else 0
        inspan=sum(1 for v in Dd if rank(Ds+[v])==rP) if Dd else 0
        print(f'   n={n:3d} parents k={ks} : D_P nonzero for {len(Ds)}, rank {rP} | census orientations {len(S)}, DIFF {len(Dd)}, d in span(D_P) {inspan}/{len(Dd)}')
    other=[x for x in L if x['n'] not in worlds]
    print('   census orientations in worlds without parent:',len(other),'DIFF',sum(1 for x in other if any(x['d'])))
