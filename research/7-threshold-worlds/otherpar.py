"""For the worlds that block, find small 'parent' knots c/q (c<400) with the same key (b,n,kappa)."""
import pickle
from math import gcd
from kappa import key
W=pickle.load(open('worlds.pkl','rb'))
want={}
for b,(own,worlds) in W.items():
    for K,v in worlds.items():
        D=sum(1 for x in v if any(x['d']))
        if D>=2 or len(v)>=40:want[K]=(len(v),D)
found={}
for c in range(3,400):
    for q in range(1,c):
        if gcd(c,q)>1:continue
        d=pow(-q,-1,c);x=(-q,(-q*d-1)//c,c,d);K=key(x,(d,x[1],c,-q))
        if K in want:found.setdefault(K,[]).append(f'{c}/{q}')
for K,(n,D) in sorted(want.items(),key=lambda t:(t[0][0],-t[1][0])):
    print(K[0],K[1],'orient',n,'DIFF',D,'parents',found.get(K,[])[:6])
