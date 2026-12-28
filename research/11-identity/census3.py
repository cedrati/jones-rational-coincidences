from lam import *
import pickle
from collections import Counter, defaultdict
def Jtor(m): return J(((1,0),(m,1)))
fam={}
for p in range(2,60):
  for k in range(1,600):
    s,a,b=F3(p,k)
    if s<3000: fam[(s,a,b)]='F3'
for n in range(2,20):
    s,a,b=F1(n)
    if s<3000: fam[(s,a,b)]='F1'
for n in range(3,20):
    s,a,b=F2(n)
    if s<3000: fam[(s,a,b)]='F2'
js=[l.split() for l in open('/home/claude/note50_doree/js.txt')]
cls=defaultdict(list); RC={}
def R(a,s):
    if (a,s) not in RC: RC[(a,s)]=rho(gam(a,s))
    return RC[(a,s)]
for _,s,x,y in js:
    s=int(s); x=int(x); y=int(y)
    key=(s,norm(Jon(x,s)))
    xs={x%s,(-x)%s,pow(x,-1,s),(-pow(x,-1,s))%s}; ys={y%s,(-y)%s,pow(y,-1,s),(-pow(y,-1,s))%s}
    for a in xs:
        Ma=R(a,s); Jv=add(Ma[1][0],mul(DEL,Ma[1][1]),-1); top=add(Ma[0][0],mul(DEL,Ma[0][1]),-1)
        for b in ys:
            Mb=R(b,s)
            if Jv!=sc(Mb[1][0],1,-1): continue
            l=add(top,sc(Mb[0][0],1,-1),-1); m=a-b
            tor=None
            for mm_ in (m,-m):
                t=Jtor(mm_)
                if norm(t)==norm(l): tor=('d',mm_,unit(l,t)); break
                if norm(prime(t))==norm(l): tor=('m',mm_,unit(l,prime(t))); break
            gold=(a*a+a-1)%s==0 and b==a-1
            cls[key].append(dict(s=s,a=a,b=b,m=m,tor=tor,gold=gold,fam=fam.get((s,a,b)),lam=l))
pickle.dump(dict(cls),open('census3.pkl','wb'))
C=Counter()
for key,L in cls.items():
    gold=any(r['gold'] for r in L)
    fm=sorted(set(r['fam'] for r in L if r['fam']))
    tor=any(r['tor'] and abs(r['m'])>=1 for r in L)
    C[('gold' if gold else 'nong', 'fam' if fm else '-', 'tor' if tor else 'nontor')]+=1
print(len(cls)); [print(k,v) for k,v in sorted(C.items())]
