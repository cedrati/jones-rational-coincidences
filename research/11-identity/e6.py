from base import *
from itertools import product
B=7
small=[((a,b),(c,d)) for a,b,c,d in product(range(-B,B+1),repeat=4) if a*d-b*c==1]
def mx(g): return max(abs(x) for r in g for x in r)
def search(tag,s,a,b):
    ga=gam(a,s); gb=gam(b,s); res=[]
    for c in small:
        X=M(ga,c,bar(ga))
        Y=M(inv(X),gb)       # gb = X * Y  -> want Y small (mod T^j right, sign)
        if mx(Y)<=B+2: res.append((c,Y))
    print(tag,(s,a,b),len(res),res[:6])
for p in (3,4,5):
  for k in (1,2): search('F3 p%d k%d'%(p,k),*F3(p,k))
for n in (3,4): search('F1',*F1(n)); search('F2',*F2(n+1))
search('G',11,3,2)
