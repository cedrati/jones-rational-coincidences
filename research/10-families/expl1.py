import sys; sys.path.insert(0,'/home/claude/note50_doree')
from lib import *
def ev(c):
    p,q=1,0
    for x in reversed(c): p,q=x*p+q,p
    return p,q
def js(cJ,cS):
    s,a=ev(cJ); s2,b=ev(cS)
    if s!=s2: return None
    J=Jon(a,s); S=Sig(b,s)
    return unit(J,S) or (('m',)+unit(J,prime(S)) if unit(J,prime(S)) else None)
# J=[x,k,1,k+z,1,y]  S=[x,k+z+2,k,1,y]
res={}
for x in range(1,7):
  for z in range(0,7):
    for y in range(1,7):
      ok=[js([x,k,1,k+z,1,y],[x,k+z+2,k,1,y]) for k in range(1,6)]
      if all(ok): print('xzy',x,z,y,ok[:2])
