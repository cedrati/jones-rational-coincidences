import gzip
from itertools import combinations
def toks(path):
    D={}
    for l in open(path):
        a,b=l.split('|'); D[tuple(map(int,a.split()))]=b.split()
    return D
O=toks('/home/claude/jones/twins/obstruction/results.txt'); F=toks('/home/claude/jones/twins/finer/finer_results.txt')
bC=lambda t: len(t)==2 and all('DIFF' in x for x in t)
bE=lambda t: len(t)==2 and not any(x.startswith('same') for x in t)
groups=[list(map(int,l.split())) for l in gzip.open('/home/claude/jones/census/coincidences.txt.gz','rt')]
res={}
missing=0
for crit,D,f in (('C',O,bC),('E',F,bE)):
    cnt={'<900':[0,0],'900-4999':[0,0],'5000-19999':[0,0]}
    for g in groups:
        p,qs=g[0],g[1:]
        par={q:q for q in qs}
        def find(x):
            while par[x]!=x: x=par[x]
            return x
        for a,b in combinations(qs,2):
            k=(p,a,b) if (p,a,b) in D else (p,b,a)
            if k not in D: missing+=1; continue
            if not f(D[k]): par[find(a)]=find(b)
        nc=len({find(q) for q in qs})
        r='<900' if p<900 else ('900-4999' if p<5000 else '5000-19999')
        cnt[r][0]+=1; cnt[r][1]+=(nc>1)
    print(crit,cnt,'total not connected',sum(v[1] for v in cnt.values()))
print('missing pair lookups',missing)
