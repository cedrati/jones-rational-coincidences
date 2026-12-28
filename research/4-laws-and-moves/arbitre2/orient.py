from sympy import factorint
from collections import defaultdict
R=defaultdict(lambda:{'same':0,'DIFF':0,'absent':0})
for path in ['/home/claude/jones/twins/obstruction/results.txt']:
    for l in open(path):
        a,b=l.split('|'); p,q1,q2=map(int,a.split()); fa=factorint(p)
        if not(len(fa)==2 and all(e==1 for e in fa.values())): continue
        L=min(fa); toks=b.split(); hit=None
        for t in toks:
            bb=int(t.split('=')[1].split(',')[0])
            if bb==L: hit='same' if 'same' in t else 'DIFF'
        R[L if L<=29 else '>29'][hit or 'absent']+=1
for k in sorted(R,key=lambda x:(isinstance(x,str),x)): print(k,dict(R[k]))
