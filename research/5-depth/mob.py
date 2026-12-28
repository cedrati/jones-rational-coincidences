import sys,random,cmath
sys.setrecursionlimit(10000)
exec(open('/home/claude/note42_seuil/conj12.py').read().split("# the published")[0])
from math import gcd
def S(a,s): return RS(a+s,s)[1]
def val(P,z):
    v=0
    for c in reversed(P): v=v*z+c
    return v
roots={k:cmath.exp(2j*cmath.pi/k) for k in (2,3,4,5,6,8,10,12)}
def profile(P,Q):
    # for each root: 'eq' if equal, 'unit' if equal up to sign*z^j (a rotation / flip), 'no' otherwise
    out=[]
    for k,z in roots.items():
        x,y=val(P,z),val(Q,z)
        if abs(x-y)<1e-6*max(1,abs(x)): out.append('='); continue
        if abs(abs(x)-abs(y))<1e-6*max(1,abs(x)) and abs(x)>1e-9:
            r=x/y; ok=any(abs(r-s*z**j)<1e-6 for s in (1,-1) for j in range(k))
            out.append('±' if ok else '|'); continue
        out.append('.')
    return ''.join(out)
quasi=[tuple(int(x.split('=')[1]) for x in l.split()[:3]) for f in ('w12000.txt','w22.txt','w30.txt') for l in open(f) if 'kmin=4' in l]
from collections import Counter
cq=Counter(profile(S(a,s),S(b,s)) for s,a,b in quasi)
print('roots order:',list(roots))
print('quasi-twins (96):',cq.most_common(6))
# controls: kmin=3 pairs and random pairs with same (N,a*-a)
k3=[tuple(int(x.split('=')[1]) for x in l.split()[:3]) for f in ('w12000.txt',) for l in open(f) if 'kmin=3' in l][:96]
#print('kmin=3 pairs (96):',Counter(profile(S(a,s),S(b,s)) for s,a,b in k3).most_common(6))
random.seed(1); ctrl=[]
while len(ctrl)<96:
    s=random.randrange(3000,12000); a,b=random.sample(range(1,s),2)
    if gcd(a,s)==1 and gcd(b,s)==1: ctrl.append((s,a,b))
#print('random pairs (96):',Counter(profile(S(a,s),S(b,s)) for s,a,b in ctrl).most_common(6))
# proper control: pairs with same (N, a*-a), separated at order 2 (generic) and order 3
def N(a,s):
    n=-1;x,y=s,a
    while y:n+=x//y;x,y=y,x%y
    return n
def jet_eq(P,Q,k):
    import math
    return all(sum(c*math.comb(i,j) for i,c in enumerate(P))==sum(c*math.comb(i,j) for i,c in enumerate(Q)) for j in range(k+1))
random.seed(2); c2=[]; c3=[]
while len(c2)<200 or len(c3)<60:
    s=random.randrange(3000,30000); G={}
    for a in range(1,s):
        if gcd(a,s)!=1: continue
        ai=pow(a,-1,s)
        if a>(s-ai)%s: continue
        G.setdefault((N(a,s),ai-a),[]).append(a)
    for L in G.values():
        if len(L)<2: continue
        a,b=random.sample(L,2); P,Q=S(a,s),S(b,s)
        if P==Q: continue
        if jet_eq(P,Q,2):
            if len(c3)<60: c3.append((s,a,b))
        elif len(c2)<200: c2.append((s,a,b))
print('same (N,a*-a), split at order 2 (200):',Counter(profile(S(a,s),S(b,s)) for s,a,b in c2).most_common(5))
print('same (N,a*-a), split at order 3 (%d):'%len(c3),Counter(profile(S(a,s),S(b,s)) for s,a,b in c3).most_common(5))
