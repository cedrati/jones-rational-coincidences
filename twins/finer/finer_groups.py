"""usage: python3 finer_groups.py finer_results.txt coincidences.txt.gz constructions.txt.gz"""
import sys,gzip,collections
R={}
for l in open(sys.argv[1]):
    a,b=l.split('|');o=b.split();assert o and not any(x.startswith(('ERR','big')) for x in o),l
    free=o[-1].startswith('same') or o[-1]=='-';assert free or len(o)==2,l
    R[tuple(map(int,a.split()))]=(free,o)
g=lambda p,a,b:R.get((p,a%p,b%p)) or R[p,b%p,a%p]
T=collections.Counter();n=0;out=open('finer_groups_not_connected.txt','w')
for l in gzip.open(sys.argv[2],'rt'):
    if not l[0].isdigit():continue
    p,*Q=map(int,l.split());c={q:q for q in Q}
    def f(q):
        while c[q]!=q:q=c[q]
        return q
    for i in range(len(Q)):
        for j in range(i+1,len(Q)):
            n+=1
            if g(p,Q[i],Q[j])[0]:c[f(Q[i])]=f(Q[j])
    bad=len({f(q) for q in Q})>1;T['below 900' if p<900 else '900 to 4999' if p<5000 else '5000 to 19999',bad]+=1
    if bad:out.write(l)
assert n==len(R)==32793
print('pairs blocked:',sum(not v[0] for v in R.values()),' of which not by the first test:',sum(not v[0] and v[1]!=['D0','D0'] for v in R.values()))
for k in ('below 900','900 to 4999','5000 to 19999'):print(k,': groups',T[k,False]+T[k,True],', not connected',T[k,True])
C=collections.Counter()
for l in gzip.open(sys.argv[3],'rt'):
    f=l.split(' ',5);p,a,b=map(int,f[:3]);C['with a flip' if int(f[4]) else 'without flip','not blocked' if g(p,a,b)[0] else 'BLOCKED']+=1
for k,v in sorted(C.items()):print('constructions',*k,':',v)
if C['without flip','BLOCKED']:sys.exit('ERROR')
