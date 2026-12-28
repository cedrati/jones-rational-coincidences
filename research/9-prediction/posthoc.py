"""POST-HOC analysis (after the frozen test): probe at C=5000, scale-normalised probe C=k*b, sensitivity to N0,
predictions on UNDETERMINED worlds. Nothing here was used to choose the frozen rule."""
import pickle
from collections import defaultdict,Counter
from lib import X0,rank
from rules import score
F=pickle.load(open('features.pkl','rb'));LT=pickle.load(open('labels_train.pkl','rb'));LS=pickle.load(open('labels_test.pkl','rb'))
el=defaultdict(list)
for l in open('probe_5000.txt'):
    b,n,k,c,a,nr=map(int,l.split());el[(b,n,k)].append((c,a,nr))
models={};R={}
for K,f in F.items():
    b=f['b']
    if b not in models:models[b]=X0(b*b)
    M=models[b];rows=[]
    for c,a,nr in sorted(el.get(K,[])):
        dl=pow(a,-1,c);be=(a*dl-1)//c;m=c//b;num=nr*(dl-a)-nr*nr*m
        h=(a+nr*m,be+num//b,c,dl-nr*m);ht=(h[3],h[1],h[2],h[0]);P=M.id(b,nr)
        f1=[0]*M.m;M.walk((a,be,c,dl),P,f1,1);g=M.coords(f1);M.walk(ht,P,f1,-1);d=M.coords(f1)
        rows.append((c,g,d))
    def rk(C,which):
        V=[r[which] for r in rows if r[0]<=C and any(r[which])];return rank(V) if V else 0
    R[K]=dict(rplus5000=rk(5000,2),rimg5000=rk(5000,1),rplus_40b=rk(40*b,2),rplus_80b=rk(80*b,2),rimg_40b=rk(40*b,1),
              cfirst=min([r[0] for r in rows if any(r[2])],default=None),cfirst_odd=min([r[0] for r in rows if any(r[2]) and r[0]%2],default=None))
pickle.dump(R,open('posthoc.pkl','wb'))
lab={**LT['lab'],**LS['lab']};np={**LT['np'],**LS['np']};nb={**LT['nb'],**LS['nb']}
def ev(tag,pred,keys,N0=5):
    D=[K for K in keys if nb[K]>0 or np[K]>=N0];gold=[nb[K]>0 for K in D];s=score([pred(K) for K in D],gold)
    print(f"  {tag:40s} N0={N0:2d} det {len(D):3d} pos {sum(gold):2d} TP {s['tp']:2d} FP {s['fp']:2d} FN {s['fn']:2d} TN {s['tn']:3d} bal {s['bal']:.3f}")
test=[K for K in LS['lab']];train=[K for K in LT['lab']]
rules=[('FROZEN R08 V+(C=1000)>0',lambda K:F[K]['rplus1000']>0),('R09 V+(C=2000)>0',lambda K:F[K]['rplus2000']>0),
       ('V+(C=5000)>0',lambda K:R[K]['rplus5000']>0),('V+(C=40b)>0',lambda K:R[K]['rplus_40b']>0),('V+(C=80b)>0',lambda K:R[K]['rplus_80b']>0),
       ('img(C=2000)>=5',lambda K:F[K]['rimg2000']>=5),('img(C=5000)>=5',lambda K:R[K]['rimg5000']>=5),('baseline b>=23',lambda K:F[K]['b']>=23)]
for name,keys in (('TRAIN',train),('TEST',test)):
    print(name)
    for N0 in (5,10,20):
        for t,p in rules:ev(t,p,keys,N0)
print('\nFN of the frozen rule (test): first DIFF element found by probe (any c / odd c), V+ ranks')
for K in test:
    if lab[K]=='BLOCKING' and F[K]['rplus1000']==0:
        f=F[K];r=R[K];print(f"  {f['cmin']}/{f['q']} b={f['b']} first blocked pair {LS['first'][K]} | probe first DIFF c={r['cfirst']} (odd {r['cfirst_odd']}) V+2000={f['rplus2000']} V+5000={r['rplus5000']} img5000={r['rimg5000']}")
print('\nV+(5000)>0 but NON-BLOCKING / UNDETERMINED:')
for K in train+test:
    if R[K]['rplus5000']>0 and lab[K]!='BLOCKING':print('  ',F[K]['cmin'],F[K]['q'],K[0],lab[K],np[K],R[K])
print('\nUNDETERMINED test worlds: predicted BLOCKING by frozen rule:',sum(F[K]['rplus1000']>0 for K in test if lab[K]=='UNDETERMINED'),'of',sum(lab[K]=='UNDETERMINED' for K in test),
      '| by V+(5000):',sum(R[K]['rplus5000']>0 for K in test if lab[K]=='UNDETERMINED'))
print('lead: blocking worlds where the probe sees V+>0 at c below the first blocked pair:',
      sum(1 for K in train+test if lab[K]=='BLOCKING' and R[K]['cfirst'] and R[K]['cfirst']<({**LT['first'],**LS['first']}[K])),'of',sum(lab[K]=='BLOCKING' for K in train+test))
