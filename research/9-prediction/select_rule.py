"""Mechanical selection on TRAINING labels only; writes rule.txt (frozen) with timestamp."""
import pickle,datetime
from rules import load,ev,score
F=pickle.load(open('features.pkl','rb'));L=pickle.load(open('labels_train.pkl','rb'))['lab']
D=[K for K,l in L.items() if l!='UNDETERMINED'];gold=[L[K]=='BLOCKING' for K in D]
best=None;lines=[]
for rid,name,expr in load():
    s=score([ev(expr,F[K]) for K in D],gold);lines.append(f"{rid} {name:45s} TP {s['tp']} FP {s['fp']} FN {s['fn']} TN {s['tn']} bal {s['bal']:.3f}")
    if best is None or s['bal']>best[3]['bal']+1e-12:best=(rid,name,expr,s)
print('\n'.join(lines))
ts=datetime.datetime.utcnow().strftime('%Y-%m-%dT%H:%M:%SZ')
open('rule.txt','w').write(f"FROZEN {ts} (training = {len(D)} determined worlds with cmin<=31, {sum(gold)} BLOCKING)\n"
  f"rule {best[0]}: {best[1]}\nexpr: {best[2]}\ntraining: {best[3]}\n\nall candidates on training:\n"+'\n'.join(lines)+'\n')
print('FROZEN',best[0],best[1])
