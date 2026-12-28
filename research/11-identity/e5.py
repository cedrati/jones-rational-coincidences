from base import *
def cf(p,q):
    r=[]
    while q:
        a=p//q; r.append(a); p,q=q,p-a*q
    return r
def show(tag,s,a,b):
    ga=gam(a,s); gb=gam(b,s); D=M(inv(gb),ga)
    c,d=D[0][0],D[1][0]
    if d<0: c,d=-c,-d
    print(tag,(s,a,b),'s/a',cf(s,a),'s/b',cf(s,b),' D:',d,c%d,cf(d,c%d), 'tw',a-ga[1][1])
for p in (3,4):
  for k in (1,2,3): show('F3 p%d k%d'%(p,k),*F3(p,k))
for n in (3,4,5): show('F1',*F1(n)); show('F2',*F2(n+1))
for s,a in [(11,3),(19,4),(29,5),(31,12),(41,5)]: show('G',s,a,a-1)
