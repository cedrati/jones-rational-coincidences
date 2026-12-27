"""usage: python3 regular_groups.py results_first_test.txt new37_results.txt coincidences.txt.gz finer_groups_not_connected.txt
Blocked pairs = blocked by the first test (note C) + blocked at the regular point l = 17. The groups must be the reference list."""
import sys,gzip,collections
old={}
for l in open(sys.argv[1]):
    a,b=l.split('|');p,x,y=map(int,a.split());b=b.split();old[p,x%p,y%p]=len(b)==2 and all(z.endswith('DIFF') for z in b)
new={tuple(map(int,l.split('|')[0].split())) for l in open(sys.argv[2]) if 'same' not in l and 'D17' in l}
assert len(new)==37 and not any(old.get(k,False) for k in new)
g=lambda p,a,b:any(old.get(k,False) or k in new for k in((p,a%p,b%p),(p,b%p,a%p)))
out=[];n=0;T=collections.Counter()
for l in gzip.open(sys.argv[3],'rt'):
    if not l[0].isdigit():continue
    p,*Q=map(int,l.split());c={q:q for q in Q}
    def f(q):
        while c[q]!=q:q=c[q]
        return q
    for i in range(len(Q)):
        for j in range(i+1,len(Q)):
            if g(p,Q[i],Q[j]):n+=1
            else:c[f(Q[i])]=f(Q[j])
    if len({f(q) for q in Q})>1:out.append(l);T['below 5000' if p<5000 else '5000 and above']+=1
print('blocked pairs',n,'; groups not connected',len(out),dict(T))
if n!=1052 or sorted(out)!=sorted(open(sys.argv[4])):sys.exit('ERROR: not the reference list')
print('same list of groups as the reference (computed at another point)')
