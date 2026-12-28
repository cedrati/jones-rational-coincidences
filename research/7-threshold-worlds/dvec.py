"""For every twin pair and both orientations, compute b, n (t=n/b) and, if b is in the target list,
the exact vector d = coords([g]) - coords([h^tau]) in H^1-coordinates of X0(b^2) (walk started at P=(b:n)).
Output: pickle d_<b>.pkl  list of dict. usage: python3 dvec.py b1 b2 ..."""
import sys,pickle
from math import gcd
from lib import *
targets=set(map(int,sys.argv[1:]))
models={b:X0(b*b) for b in targets}
for b,M in models.items():print('b',b,'index',M.m,'genus',M.g,'cusps',M.nf,'e2',M.e2,'e3',M.e3,'#weights',len(M.cyc),flush=True)
out={b:[] for b in targets}
for line in open('/home/claude/jones/twins/obstruction/pairs.txt'):
    p,q1,q2=map(int,line.split());q1%=p;q2%=p
    for o in(0,1):
        q=q2 if o==0 else pow(q2,-1,p)
        d=pow(-q1,-1,p);g=(-q1,(-q1*d-1)//p,p,d);d2=d+q-q1;assert (-q*d2-1)%p==0
        h=(-q,(-q*d2-1)//p,p,d2);n=-(q-q1);bb=p;G=gcd(abs(n),bb);n//=G;bb//=G
        if bb not in targets:continue
        M=models[bb];P=M.id(bb,n);ht=(h[3],h[1],h[2],h[0])
        f=[0]*M.m
        assert M.walk(g,P,f,1)==P and M.walk(ht,P,f,-1)==P
        dv=M.coords(f)
        out[bb].append(dict(p=p,q1=q1,q2=q2,o=o,n=n%bb,d=dv,g=g,ht=ht,P=P))
for b in targets:
    pickle.dump(out[b],open(f'd_{b}.pkl','wb'))
    L=out[b];nz=[x for x in L if any(x['d'])]
    print('b',b,'orientations',len(L),'DIFF',len(nz),'rank span d',rank([x['d'] for x in nz]),flush=True)
