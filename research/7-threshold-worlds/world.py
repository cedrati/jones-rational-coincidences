"""Group census orientations by world (b,n,kappa); own parents b/k; per world: counts, DIFF, rank span d."""
import sys,pickle
from math import gcd
from collections import defaultdict
from kappa import al,key
from lib import rank
res={}
for b in map(int,sys.argv[1:]):
    own={}
    for q in range(1,b):
        if gcd(b,q)>1:continue
        d=pow(-q,-1,b);x=(-q,(-q*d-1)//b,b,d);K=key(x,(d,x[1],b,-q))
        if K and K[0]==b:own.setdefault(K,[]).append(q)
    L=pickle.load(open(f'd_{b}.pkl','rb'));W=defaultdict(list)
    for x in L:
        p,q1=x['p'],x['q1'];q=x['q2'] if x['o']==0 else pow(x['q2'],-1,p)
        d=pow(-q1,-1,p);G=(-q1,(-q1*d-1)//p,p,d);d2=d+q-q1;H=(-q,(-q*d2-1)//p,p,d2)
        K=key(G,H);x['key']=K;W[K].append(x)
    print(f'b={b}: worlds {len(W)}, own parents {len(own)}')
    for K,v in sorted(W.items(),key=lambda kv:-len(kv[1])):
        D=[x['d'] for x in v if any(x['d'])]
        tag=f"{b}/{own[K]}" if K in own else '-'
        if len(v)>=5 or D:print(f'   n={K[1]:3d} parent {tag:12s} orientations {len(v):5d} DIFF {len(D):4d} rank {rank(D) if D else 0}')
    res[b]=(own,dict(W))
pickle.dump(res,open('worlds.pkl','wb'))
