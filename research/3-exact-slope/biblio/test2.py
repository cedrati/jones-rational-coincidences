import sys; sys.path.insert(0,'.')
from test_lasker import *
print("a s | N D a* | num'(1) Lem6.1 | den'(1) Cor6.2(1-D) Cor6.2(D-1)")
cnt={'lem':0,'cA':0,'cB':0,'n':0}
for s in range(2,14):
  for a in range(1,s):
    if gcd(a,s)!=1: continue
    x=F(a,s); num,den=normalised_numden(mgo(x)); D=depth(x); ai=pow(a,-1,s)
    N=S_ours(a,s)[1].degree()
    lem=F(D*s+ai-a,2); cA=F(1-a*a+s*ai+s*s*(1-D),2*a); cB=F(1-a*a+s*ai+s*s*(D-1),2*a)
    n1,d1_=d1(num),d1(den)
    cnt['n']+=1; cnt['lem']+=(lem==n1); cnt['cA']+=(cA==d1_); cnt['cB']+=(cB==d1_)
    if s<=8: print(a,s,'|',N,D,ai,'|',n1,lem,'|',d1_,cA,cB)
print(cnt)
