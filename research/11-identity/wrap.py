from f4 import test, cfval
import itertools, random, sys
from collections import Counter
def suf1(w): return [1,w[0]-1]+list(w[1:])
def run(ca,cb,sufrule,ws):
    C=Counter(); fails=[]
    for w in ws:
        A=list(w)+list(ca)+sufrule(w); B=list(w)+list(cb)+sufrule(w)
        if min(A+B)<=0: continue
        r=test(A,B); C[r if isinstance(r,str) else 'ok']+=1
        if r=='no' or r=='ds': fails.append((w,A,B,r))
    return C,fails[:5]
ws=[w for L in (1,2,3) for w in itertools.product(range(1,6),repeat=L) if w[0]>=2]
for ca,cb in [((1,1,3),(5,1)),((3,2,1),(2,5)),((1,2,1,2),(2,1,4))]:
    for name,rule in [('1,w0-1,w..',suf1),('1,w0-1,wR',lambda w:[1,w[-1]-1]+list(w[-2::-1]) if len(w)>1 else [1,w[0]-1]),('wR',lambda w:list(w[::-1]))]:
        C,f=run(ca,cb,rule,ws); print(ca,cb,name,dict(C),f[:2])
