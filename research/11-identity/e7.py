from base import *
from itertools import product
B=8
small=[((a,b),(c,d)) for a,b,c,d in product(range(-B,B+1),repeat=4) if a*d-b*c==1]
def mx(g): return max(abs(x) for r in g for x in r)
ops={'id':lambda g:g,'bar':bar,'inv':inv,'tr':tr,'ibar':lambda g:inv(bar(g)),'itr':lambda g:inv(tr(g)),'S.':lambda g:M(S_,g)}
def search(tag,s,a,b):
    ga=gam(a,s); gb=gam(b,s); out=[]
    for nm,f in ops.items():
        G=f(ga); best=None
        for X in small:
            Y=M(inv(M(X,G)),gb)
            sz=mx(X)+mx(Y)
            if best is None or sz<best[0]: best=(sz,X,Y)
        out.append((nm,best))
    print(tag,(s,a,b)); [print('   ',o) for o in out]
