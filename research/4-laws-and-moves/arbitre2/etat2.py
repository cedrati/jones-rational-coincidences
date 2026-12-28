from math import gcd
from sympy import factorint
F={}
for l in open('/home/claude/jones/twins/finer/finer_results.txt'):
    a,b=l.split('|');k=tuple(map(int,a.split()));F[k]=b.split()
O={}
for l in open('/home/claude/jones/twins/obstruction/results.txt'):
    a,b=l.split('|');k=tuple(map(int,a.split()));O[k]=b.split()
S2={}
for l in open('/home/claude/note42_seuil/sm200.txt'):
    a,b=l.split('|');k=tuple(map(int,a.split()));S2[k]=b.split()
crit={'Eboth':lambda k:len(F[k])==2 and not any(t.startswith('same') for t in F[k]),
 'Efirst':lambda k:len(F[k])==2,'C1':lambda k:'DIFF' in O[k][0],
 'sm200any':lambda k:any('DIFF' in t for t in S2[k]),'sm200first':lambda k:'DIFF' in S2[k][0]}
res={}
for k in F:
    p,q1,q2=k; fa=factorint(p); m=p//gcd(p,q2-q1); n=p//gcd(p,q1*q2-1)
    keys={'minprime':min(fa),'minmn':min(m,n),'maxmn':max(m,n),'b1':int(O[k][0].split('=')[1].split(',')[0])}
    for kn,v in keys.items():
        for g in ('17','>=23'):
            ok=(v==17) if g=='17' else (v>=23)
            if not ok: continue
            for cn,c in crit.items():
                r=res.setdefault((kn,g,cn),[0,0]); r[0]+=1; r[1]+=c(k)
for k,v in sorted(res.items()):
    flag=' <==' if v[1] in (23,557) or v[0] in (322,1067) else ''
    print(k,v,flag)
