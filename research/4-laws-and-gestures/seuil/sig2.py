from sig import *
import itertools
def evencf_minus(p,q):
    q%=p
    if q%2: q-=p
    out=[];x,y=p,q
    while y:
        c2=2*round(Fraction(x,y)/2)
        r=c2*y-x   # x/y = c2 - r/y
        out.append(c2//2); x,y=y,r
    return out
sg=lambda v:1 if v>0 else -1
forms={'plus':evencf,'minus':evencf_minus}
cands={}
for fn,f in forms.items():
    cands[fn+'_all']=lambda c:sum(sg(v) for v in c)
    cands[fn+'_alt']=lambda c:sum(sg(v)*(-1)**i for i,v in enumerate(c))
    cands[fn+'_odd']=lambda c:sum(sg(c[i]) for i in range(0,len(c),2))
    cands[fn+'_even']=lambda c:sum(sg(c[i]) for i in range(1,len(c),2))
def _t():
  for fn,f in forms.items():
   for k in ['_all','_alt','_odd','_even']:
    for s in (1,-1):
        bad=0
        for p in range(3,120,2):
            for q in range(1,p):
                if gcd(p,q)!=1: continue
                if s*cands[fn+k](f(p,q))!=murasugi_sig(p,q): bad+=1
        print(fn,k,s,bad)
