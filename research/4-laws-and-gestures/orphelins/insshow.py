import sys,sympy
from verify import *
for l in open(sys.argv[1]):
    t=l.split()
    if t[3]=='None': continue
    s,a,b,xa,u,i,B,xb,v,k,B2=t; i=int(i);k=int(k)
    pu=[u[:i],u[i:]];pv=[v[:k],v[k:]]
    ok=verify(pu,[B],pv,[B2])
    idx=1 if u[-1]=='R' else 0
    ss=[den(build(pu,[B],tt))[idx] for tt in range(4)]
    sw=B2[::-1].translate(str.maketrans('LR','RL'))
    rel='rot' if B2 in {B[r:]+B[:r] for r in range(len(B))} else ('swrev' if B2 in {sw[r:]+sw[:r] for r in range(len(B))} else 'other')
    print(s,a,b,ok,'B=',B,'B*=',B2,rel,'pos',i,k,'s_t=',ss[:3],'gcd',sympy.gcd(ss[0],ss[1]), [sympy.factorint(x) for x in ss[1:3]])
