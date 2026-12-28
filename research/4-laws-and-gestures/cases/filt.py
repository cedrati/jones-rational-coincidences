import pickle,sys
from collections import defaultdict
from ql import norm
data=pickle.load(open('rootdata_200.pkl','rb'))
def span(p): return max(p)-min(p)
def cslope2(p):  # 2*centred slope
    lo,hi=min(p),max(p); return sum(c*(2*e-(lo+hi)) for e,c in p.items())
info={}
g5=set()
for (s,a),(J,C,r) in data.items():
    ai=pow(a,-1,s); b=(a*ai-1)//s; g5.add((a%5,b%5,s%5,ai%5))
    info[(s,a)]=dict(J=norm(J),S=norm(C),sJ=span(J),sS=span(C),cJ=cslope2(J),cS=cslope2(C),rJ=tuple(r[n][0] for n in (2,3,4,5)),rS=tuple(r[n][1] for n in (2,3,4,5)),ai=ai)
print('classes of SL2(Z/5) seen:',len(g5))
bys=defaultdict(list)
for (s,a) in info: bys[s].append(a)
cnt={t:[0]*5 for t in ('SS','JJ','JS')}
for s,As in bys.items():
    for a in As:
        A=info[(s,a)]
        for b in As:
            B=info[(s,b)]
            for t,X,Y,cong in (('SS','S','S',(A['ai']-a-B['ai']+b)%s==0 and b!=a and b!=s-A['ai']),
                               ('JJ','J','J',(A['ai']+a-B['ai']-b)%s==0 and b!=a and b!=A['ai']),
                               ('JS','J','S',(-(A['ai']+a)-(B['ai']-b))%s==0)):
                if not cong: continue
                c=cnt[t]; c[0]+=1
                if A['s'+X]!=B['s'+Y]: continue
                c[1]+=1
                if A['c'+X]!=B['c'+Y]: continue
                c[2]+=1
                if A['r'+X]!=B['r'+Y]: continue
                c[3]+=1
                if A[X]==B[Y]: c[4]+=1
for t in cnt: print(t,'ordered pairs s<200: congruence, +span, +exact centred slope, +roots n=2..5, equal :',cnt[t])
# which root condition matters for JS after slope
