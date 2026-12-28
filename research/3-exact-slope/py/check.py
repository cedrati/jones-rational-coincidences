import itertools, random
from math import gcd
def ev_step(k,M):  # B(k) at q=1 times M
    (a,b),(c,d)=M; return ((k+1)*a-c,(k+1)*b-d),(a,b)
cnt=0
for n in range(0,7):
  for K in itertools.product(range(1,5),repeat=n):
    M=((1,0),(0,1))
    for k in reversed(K): M=ev_step(k,M)
    (r,m01),(sK,m11)=M; t=-m01; b=-m11
    assert 0<=t and b<=t and 1<=sK-b<=r-t and 0<=sK<r and r*m11-m01*sK==1; cnt+=1
print('invariants ok',cnt)
# final formula via exact polynomials
import sys; sys.path.insert(0,'/home/claude/note42_seuil')
exec(open('/home/claude/note42_seuil/conj12.py').read().split('# the published')[0])
c2=0
for s in range(2,80):
  for a in range(1,s):
    if gcd(a,s)!=1: continue
    for n in (1,2,3):
      R,S=RS(a+n*s,s); N=len(S)-1; d=sum(i*v for i,v in enumerate(S))
      assert S[-1]==1 and 2*d==N*s+pow(a,-1,s)-a; c2+=1
print('formula ok',c2)
