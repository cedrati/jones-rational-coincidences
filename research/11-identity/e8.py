import pickle
from lam import *
from collections import Counter
O=pickle.load(open('e2_600.pkl','rb'))
def Jtor(m): return J(((1,0),(m,1)))
seen=set(); C=Counter(); rows=[]
for r in O:
    s,a,b,d=r[:4]
    if (s,a,b) in seen: continue
    seen.add((s,a,b))
    l=lam_of(s,a,b); m=a-b
    tor=None
    for mm_ in (m,-m):
        t=Jtor(mm_)
        if norm(t)==norm(l): tor=('d',mm_,unit(l,t))
        elif norm(prime(t))==norm(l): tor=('m',mm_,unit(l,prime(t)))
        if tor: break
    ai=pow(a,-1,s); bi=pow(b,-1,s)
    rows.append((s,a,b,m,tor))
    if tor:
        mabs=abs(m)
        C[(tor[0],tor[1]>0, tor[2], s%mabs if mabs>1 else 0, (s%mabs-mabs) if mabs>1 else 0)]+=0
        C[('tor',tor[0],tor[2], 's=+1' if (s-1)%mabs==0 else ('s=-1' if (s+1)%mabs==0 else 'other'))]+=1
    else: C['nontor']+=1
for k,v in sorted(C.items(),key=lambda x:-x[1]):
    if v: print(k,v)
pickle.dump(rows,open('rows600.pkl','wb'))
