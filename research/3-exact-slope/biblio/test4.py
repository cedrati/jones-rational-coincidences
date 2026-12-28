import sys; sys.path.insert(0,'.')
from test_lasker import *
def polys(x, inv=False):
    e=mgo(x)
    if inv: e=sp.cancel(e.subs(q,1/q))
    return normalised_numden(e)
cases=[(a,s) for s in range(3,13) for a in range(1,s) if gcd(a,s)==1]
cands={'a/b':lambda a,b:F(a,b),'a/b+1':lambda a,b:F(a,b)+1,'b/a':lambda a,b:F(b,a),'1-a/b':lambda a,b:1-F(a,b)}
for name,f in cands.items():
  for inv in (False,True):
    for which in ('num','den'):
      res={}
      for a,b in cases:
        num,den=polys(f(a,b),inv); P = num if which=='num' else den
        v=d1(P); ai=pow(a,-1,b)
        for dname,D in (('Dv4',depth(F(a,b))),('Dv1',depth(F(a,b))+1)):
          for tag,val in (('Lem',F(D*b+ai-a,2)),('Lem_numshift',None),('Cor(1-D)',F(1-a*a+b*ai+b*b*(1-D),2*a)),('Cor(D-1)',F(1-a*a+b*ai+b*b*(D-1),2*a))):
            if val is None: continue
            res[(dname,tag)]=res.get((dname,tag),0)+(v==val)
      hits={k:v for k,v in res.items() if v}
      print(name,'q^-1' if inv else 'q',which,hits)
# Our numerator formula check
ok=0
for a,b in cases:
    R,S=S_ours(a,b); N=S.degree(); ast=pow(a,-1,b); k=(a*ast-1)//b
    ok+= 2*d1(R)==(N-1)*a+b+k
print('2R(1)\'=(N-1)a+b+k for ',ok,'of',len(cases),'(R = numerator of a/b+1 in our matrices)')
ok=0
for a,b in cases:
    num,den=polys(F(a,b)); N=den.degree(); ast=pow(a,-1,b); k=(a*ast-1)//b
    ok+= 2*d1(num)==(N-1)*a+b+k - 0
    if b<6: print(a,b,num.as_expr(),den.as_expr())
print('MGO num of a/b: 2num\'(1)=(N-1)a+b+k :',ok)
