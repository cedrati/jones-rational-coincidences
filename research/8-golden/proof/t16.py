import pickle, itertools, time
from lib import *
reps=pickle.load(open('reps.pkl','rb')); rest=pickle.load(open('rest.pkl','rb'))
def cf(p,q):
    o=[]
    while q: o.append(p//q); p,q=q,p%q
    return o
def ev(c):
    p,q=1,0
    for x in reversed(c): p,q=x*p+q,p
    return p,q
def vecs(n,maxones=4):
    out=[]
    for k in range(0,maxones+1):
        for S in itertools.combinations(range(n),k):
            out.append(tuple(1 if i in S else 0 for i in range(n)))
    return out
def js(cJ,cS):
    s,a=ev(cJ); s2,b=ev(cS)
    if s!=s2 or gcd(a,s)!=1 or gcd(b,s)!=1: return False
    J=Jon(a,s); S=Sig(b,s)
    return bool(unit(J,S) or unit(J,prime(S)))
fam={}; t0=time.time()
for (s,x,y) in rest:
    if time.time()-t0>420: break
    g,R=reps[(s,x,y)]
    a,b=min(R,key=lambda ab:(len(cf(s,ab[0]))+len(cf(s,ab[1])),ab))
    cJ,cS=cf(s,a),cf(s,b)
    found=None
    for v in vecs(len(cJ)):
        if not any(v): continue
        for w in vecs(len(cS)):
            c1=[c+e for c,e in zip(cJ,v)]; d1=[c+e for c,e in zip(cS,w)]
            if ev(c1)[0]!=ev(d1)[0]: continue
            if js(c1,d1):
                c2=[c+2*e for c,e in zip(cJ,v)]; d2=[c+2*e for c,e in zip(cS,w)]
                if js(c2,d2): found=(v,w); break
        if found: break
    fam[(s,x,y)]=(cJ,cS,found)
pickle.dump(fam,open('fam.pkl','wb'))
n=len(fam); k=sum(1 for v in fam.values() if v[2])
print('tested',n,'extendable',k, time.time()-t0)
for kk,v in list(fam.items())[:40]: print(kk,v)
