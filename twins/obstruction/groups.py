"""usage: python3 groups.py results.txt coincidences.txt.gz [constructions.txt.gz]
Keeps the pairs that are not blocked, and lists the groups of twins that fall into several pieces."""
import sys,gzip,collections
R={}
for l in open(sys.argv[1]):
    a,b=l.split('|');k=tuple(map(int,a.split()));o=b.split()
    assert o and all(x.endswith((':same',':DIFF')) for x in o),l
    R[k]=any(x.endswith(':same') for x in o)      # True: not blocked
    assert R[k] or len(o)==2,l                    # blocked needs both orientations
out=open('groups_not_connected.txt','w');T=collections.Counter();n=0
for l in gzip.open(sys.argv[2],'rt'):
    if not l[0].isdigit():continue
    p,*Q=map(int,l.split());c={q:q for q in Q}
    def f(q):
        while c[q]!=q:q=c[q]
        return q
    for i in range(len(Q)):
        for j in range(i+1,len(Q)):
            v=R[p,Q[i],Q[j]] if (p,Q[i],Q[j]) in R else R[p,Q[j],Q[i]]
            n+=1
            if v:c[f(Q[i])]=f(Q[j])
    bad=len({f(q) for q in Q})>1;T['below 900' if p<900 else '900 to 4999' if p<5000 else '5000 to 19999',bad]+=1
    if bad:out.write(l)
assert n==len(R);print(n,'pairs, blocked:',sum(not v for v in R.values()))
for k in ('below 900','900 to 4999','5000 to 19999'):print(k,': groups',T[k,False]+T[k,True],', not connected',T[k,True])
if len(sys.argv)>3:
    C=collections.Counter()
    for l in gzip.open(sys.argv[3],'rt'):
        f=l.split(' ',5);k=tuple(map(int,f[:3]));v=R[k] if k in R else R[k[0],k[2],k[1]];C['with a flip' if int(f[4]) else 'without flip','not blocked' if v else 'BLOCKED']+=1
    for k,v in sorted(C.items()):print('constructions',*k,':',v)
    if C['without flip','BLOCKED']:raise SystemExit('ERROR: a pair built without a flip is blocked')
    if sum(C.values())!=32792:raise SystemExit('ERROR: number of constructions')
