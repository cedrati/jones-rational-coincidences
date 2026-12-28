"""Step 0 (no labels): world key (b,n,kappa) of both orientations of every census pair.
Orientation o=0: q=q2 ; o=1: q=q2^-1 mod p  (as in note47/dvec.py). Output keys.pkl: dict (p,q1,q2)->[K0,K1]."""
import pickle
from kappa import key
out={}
for line in open('/home/claude/jones/twins/obstruction/pairs.txt'):
    p,q1,q2=map(int,line.split());Q1,Q2=q1%p,q2%p;Ks=[]
    for o in (0,1):
        q=Q2 if o==0 else pow(Q2,-1,p)
        d=pow(-Q1,-1,p);G=(-Q1,(-Q1*d-1)//p,p,d);d2=d+q-Q1;H=(-q,(-q*d2-1)//p,p,d2)
        Ks.append(key(G,H))
    out[(p,q1,q2)]=Ks
pickle.dump(out,open('keys.pkl','wb'))
print(len(out),'pairs; orientations with key None:',sum(k is None for v in out.values() for k in v))
