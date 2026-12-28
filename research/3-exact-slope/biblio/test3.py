import sys; sys.path.insert(0,'.')
from test_lasker import *
def polys(x, inv=False):
    e=mgo(x)
    if inv: e=sp.cancel(e.subs(q,1/q))
    return normalised_numden(e)
cases=[]
for s in range(3,12):
  for a in range(1,s):
    if gcd(a,s)==1: cases.append((a,s))
cands={'a/b':lambda a,b:F(a,b),'a/b+1':lambda a,b:F(a,b)+1,'a/b+2':lambda a,b:F(a,b)+2,'b/a':lambda a,b:F(b,a),'1-a/b':lambda a,b:1-F(a,b),'2-a/b':lambda a,b:2-F(a,b)}
for name,f in cands.items():
  for inv in (False,True):
    for which in ('num','den'):
      okL=0; okA=0; okB=0
      for a,b in cases:
        num,den=polys(f(a,b),inv)
        P = num if which=='num' else den
        D=depth(F(a,b)); ai=pow(a,-1,b)
        v=d1(P)
        okL+= v==F(D*b+ai-a,2)
        okA+= v==F(1-a*a+b*ai+b*b*(1-D),2*a)
        okB+= v==F(1-a*a+b*ai+b*b*(D-1),2*a)
      print(name,'q^-1' if inv else 'q   ',which,'Lem6.1',okL,'Cor(1-D)',okA,'Cor(D-1)',okB,'of',len(cases))
