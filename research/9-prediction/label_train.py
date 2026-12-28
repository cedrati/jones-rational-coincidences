"""Training labels ONLY (worlds with cmin<=31). Writes labels_train.pkl"""
import pickle
from label_lib import labels
F=pickle.load(open('features.pkl','rb'));T=[K for K,f in F.items() if f['cmin']<=31]
lab,np,nb,first=labels(T);lab2,np2,nb2,_=labels(T,pmin=2000)
pickle.dump(dict(lab=lab,np=np,nb=nb,first=first,lab_future=lab2),open('labels_train.pkl','wb'))
from collections import Counter
print('train worlds',len(T),Counter(lab.values()),' future(p>2000):',Counter(lab2.values()))
for K in sorted(T,key=lambda K:(F[K]['b'],F[K]['cmin'])):
    f=F[K];print(f"{f['cmin']}/{f['q']:<3d} b={f['b']:2d} n={f['n']:2d} {lab[K]:13s} pairs {np[K]:5d} blocked {nb[K]:4d} first {first[K]}")
