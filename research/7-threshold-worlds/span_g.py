"""Per world (b,n,kappa): rank of span of the classes [g] (walk of g from P=(b:n)), of their V- part and of d=(1+eW)[g].
usage: python3 span_g.py b..."""
import sys,pickle
from lib import *
W=pickle.load(open('worlds.pkl','rb'))
for b in map(int,sys.argv[1:]):
    M=X0(b*b);own,worlds=W[b]
    allg=[];alld=[]
    print(f'b={b} 2g={2*M.g} g={M.g}')
    for K,v in sorted(worlds.items(),key=lambda kv:-len(kv[1])):
        G=[];D=[]
        for x in v:
            f=[0]*M.m;assert M.walk(x['g'],x['P'],f,1)==x['P'];c=M.coords(f);G.append(c);D.append(x['d'])
        allg+=G;alld+=D
        rg=rank(G);rd=rank([d for d in D if any(d)]) if any(any(d) for d in D) else 0
        # V- part: [g]-sigma[g] = 2[g]-d
        rm=rank([[2*a-c for a,c in zip(g,d)] for g,d in zip(G,D)])
        if len(v)>=8 or rd:print(f'   n={K[1]:3d} parent {str(own.get(K,"-")):16s} orient {len(v):5d}  rank[g]={rg:3d}  rank V+ part (d)={rd:3d}  rank V- part={rm:3d}')
    print(f'   ALL worlds: rank[g]={rank(allg)}  rank d={rank([d for d in alld if any(d)])}  rank V-={rank([[2*a-c for a,c in zip(g,d)] for g,d in zip(allg,alld)])}')
