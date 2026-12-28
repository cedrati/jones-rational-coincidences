# Recount 'blocked' pairs among twins p = l*r (two distinct primes), by smaller prime factor
from collections import Counter, defaultdict
from sympy import factorint
def toks(path):
    D={}
    for l in open(path):
        a,b=l.split('|'); p,q1,q2=map(int,a.split()); D[(p,q1,q2)]=b.split()
    return D
O=toks('/home/claude/jones/twins/obstruction/results.txt')
F=toks('/home/claude/jones/twins/finer/finer_results.txt')
assert set(O)==set(F)
def bothC(t): return len(t)==2 and all('DIFF' in x for x in t)
def bothE(t): return len(t)==2 and not any(x.startswith('same') for x in t)
def anyE(t): return len(t)==2       # first orientation not same
def anyC(t): return any('DIFF' in x for x in t)
defs={'C_both':lambda k:bothC(O[k]),'E_both':lambda k:bothE(F[k]),'C_or_E_both':lambda k:bothC(O[k]) or bothE(F[k]),
      'E_first_orient_DIFF(2 tokens)':lambda k:anyE(F[k]),'C_any_DIFF':lambda k:anyC(O[k]),
      'an.py (o[1] not same)':lambda k: len(F[k])==2 and not F[k][1].startswith('same') and F[k][1]!='-'}
print('total pairs',len(O))
for n,f in defs.items(): print(n, sum(f(k) for k in O))
# two-prime products
cl=defaultdict(list)
for k in O:
    p=k[0]; fa=factorint(p)
    if len(fa)==2 and all(e==1 for e in fa.values()):
        l=min(fa); cl['5-19' if l<=19 and l!=17 else ('17' if l==17 else '>=23')].append(k)
    elif len(fa)==1 and list(fa.values())==[2]: cl['p^2'].append(k)
for g in ['5-19','17','>=23']:
    print(g,'pairs',len(cl[g]),{n:sum(f(k) for k in cl[g]) for n,f in defs.items()})
# smaller factor computed as in an.py (m=p/gcd(p,q2-q1), n=p/gcd(p,q1q2-1)), with m!=n, m>1
from math import gcd
G=defaultdict(lambda:[0,0,0])
for k in O:
    p,q1,q2=k; fa=factorint(p)
    if sum(fa.values())!=2: continue
    m=p//gcd(p,q2-q1); n=p//gcd(p,q1*q2-1); mm=min(m,n)
    if m==n or mm==1: continue
    g='17' if mm==17 else ('>=23' if mm>=23 else 'small')
    G[g][0]+=1; G[g][1]+=defs['an.py (o[1] not same)'](k); G[g][2]+=defs['C_or_E_both'](k)
print('an.py-style grouping [pairs, an.py-blocked, C_or_E_both]:',dict(G))
print('==== small.cpp outputs (ETAT) ====')
for path in ['/home/claude/note42_seuil/sm.txt','/home/claude/note42_seuil/sm200.txt']:
    S=toks(path)
    for g in ['5-19','17','>=23']:
        ks=cl[g]
        nd=[sum('DIFF' in x for x in S[k]) for k in ks]
        print(path.split('/')[-1],g,'pairs',len(ks),'orientations DIFF',sum(nd),'pairs >=1 DIFF',sum(x>=1 for x in nd),'pairs both DIFF',sum(x==2 for x in nd),'tokens',Counter(len(S[k]) for k in ks))
