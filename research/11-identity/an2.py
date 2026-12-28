import pickle
from collections import Counter, defaultdict
from e5 import cf
C=pickle.load(open('census3.pkl','rb'))
def ncf(s,a):
    c=cf(s,a)
    if len(c)>1 and c[-1]==1: c=c[:-2]+[c[-2]+1]
    return c
def core(A,B):
    i=0
    while i<min(len(A),len(B)) and A[i]==B[i]: i+=1
    j=0
    while j<min(len(A),len(B))-i and A[-1-j]==B[-1-j]: j+=1
    return tuple(A[i:len(A)-j]),tuple(B[i:len(B)-j]),tuple(A[:i]),tuple(A[len(A)-j:])
rules=defaultdict(list)
for key,L in C.items():
    gold=any(r['gold'] for r in L)
    if gold: continue
    best=None
    for r in L:
        s,a,b=r['s'],r['a'],r['b']
        ai=pow(a,-1,s); bi=pow(b,-1,s)
        for A in (ncf(s,a),ncf(s,ai)):
            for B in (ncf(s,b),ncf(s,bi)):
                c=core(A,B)
                sz=len(c[0])+len(c[1])
                if best is None or sz<best[0]: best=(sz,c,r)
    sz,(ca,cb,pre,suf),r=best
    tag=('F' if any(x['fam'] for x in L) else '-')+('T' if any(x['tor'] for x in L) else 'n')
    rules[(ca,cb)].append((r['s'],pre,suf,tag))
cnt=Counter(len(v) for v in rules.values())
print('rules',len(rules),'size distribution',sorted(cnt.items()))
for k,v in sorted(rules.items(),key=lambda kv:-len(kv[1]))[:25]:
    print(k,len(v),v[:4])
