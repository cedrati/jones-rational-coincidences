import pickle, glob
from collections import defaultdict, Counter
from sympy import factorint
from classes import B1,B2
from fam import val
from fam2 import shift
B=B1|B2
res=[]
for f in sorted(glob.glob('fam2_*_*.pkl')):
    if f=='fam2_0_1500.pkl': continue
    res+=pickle.load(open(f,'rb'))
print("pairs",len(res),"in family",sum(1 for _,f in res if f))
def rep(p,q):
    q%=p; qb=pow(q,-1,p); return min(q,qb,p-q,p-qb)
idx={}
for (p,a,b),f in res: idx[(p,frozenset((rep(p,a),rep(p,b))))]=(p,a,b)
st=defaultdict(Counter)
for (p,a,b),f in res:
    fc=factorint(p)
    c='pq:'+str(min(min(fc),23)) if len(fc)==2 and max(fc.values())==1 else 'autre'
    blk=(p,a,b) in B
    st[c][(blk,bool(f))]+=1
    st['tous'][(blk,bool(f))]+=1
print("classe: (bloqué?, en famille?) -> nombre")
for c in sorted(st): print(c,dict(st[c]))
# members of families through blocked pairs: blocked status
mem=Counter(); ex=[]
for (p,a,b),f in res:
    if (p,a,b) not in B or not f: continue
    A,Bw,da,db=f[0]; line=[]
    for t in range(-6,7):
        A2=shift(list(A),da,t);B2=shift(list(Bw),db,t)
        if A2 is None or B2 is None: continue
        (pa,qa),(pb,qb)=val(A2),val(B2)
        if pa>=20000 or pa<3: continue
        k=(pa,frozenset((rep(pa,qa),rep(pa,qb))))
        if k in idx:
            mem[(idx[k] in B)]+=1; line.append((pa,'B' if idx[k] in B else 'n'))
        else: mem['absent']+=1; line.append((pa,'?'))
    if len(ex)<8: ex.append(((p,a,b),line))
print("membres (t=-6..6, p<20000) des familles passant par une paire bloquée:",dict(mem))
for e in ex: print(e)
