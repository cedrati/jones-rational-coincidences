import pickle, glob, sys
from collections import Counter, defaultdict
from sympy import factorint
from fam import val
from fam2 import shift
res=[]
for f in sorted(glob.glob('fam2_*_*.pkl')):
    if f!='fam2_0_1500.pkl': res+=pickle.load(open(f,'rb'))
for l in map(int,sys.argv[1:]):
    C=Counter(); ex={}
    for (p,a,b),f in res:
        fc=factorint(p)
        if len(fc)!=2 or max(fc.values())>1 or min(fc)!=l: continue
        r=p//l
        for A,B,da,db in f[:1]:
            p1=val(shift(list(A),da,1))[0]; D=p1-p
            k=(r%l if r%l<=l//2 else r%l-l, D%(l*l)==0, D%l==0)
            C[k]+=1; ex.setdefault(k,(p,A,B,da,db,D))
    print("l=",l,dict(sorted(C.items())))
    for k,v in sorted(ex.items()): print("  ",k,v)
