"""TEST labels (31<cmin<=60), computed only after rule.txt was frozen. Evaluates frozen rule + baselines + all candidates."""
import pickle,os
from collections import Counter
from label_lib import labels
from rules import load,ev,score
assert os.path.exists('rule.txt')
F=pickle.load(open('features.pkl','rb'));T=[K for K,f in F.items() if 31<f['cmin']<=60]
lab,np,nb,first=labels(T);labf,npf,nbf,_=labels(T,pmin=1000)
pickle.dump(dict(lab=lab,np=np,nb=nb,first=first,lab_future=labf),open('labels_test.pkl','wb'))
print('test worlds',len(T),Counter(lab.values()),'| future label (pairs p>1000 only):',Counter(labf.values()))
frozen=open('rule.txt').read().split('\n')[1].split(':')[0].split()[1]
for tag,L in (('ALL pairs',lab),('pairs p>1000',labf)):
    D=[K for K in T if L[K]!='UNDETERMINED'];gold=[L[K]=='BLOCKING' for K in D]
    print(f'\n== {tag}: {len(D)} determined, {sum(gold)} BLOCKING')
    for rid,name,expr in load():
        s=score([ev(expr,F[K]) for K in D],gold)
        print(f"{'*' if rid==frozen else ' '}{name:46s} TP {s['tp']:2d} FP {s['fp']:2d} FN {s['fn']:2d} TN {s['tn']:3d} bal {s['bal']:.3f} acc {s['acc']:.3f}")
print('\nper world (determined):')
for K in sorted(T,key=lambda K:(F[K]['b'],F[K]['cmin'],F[K]['q'])):
    f=F[K]
    if lab[K]=='UNDETERMINED':continue
    print(f"{f['cmin']}/{f['q']:<3d} b={f['b']:2d} n={f['n']:2d} pr={int(f['proper'])} {lab[K]:13s} fut={labf[K][:5]} pairs {np[K]:4d} blk {nb[K]:3d} first {first[K]} | V+1000={f['rplus1000']} V+2000={f['rplus2000']} img2000={f['rimg2000']} nel1000={f['nel1000']}")
