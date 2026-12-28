import ast,sys
from verify import *
import sympy
def show_p1(h):
    xa,u,i,j,xb,v,k,l,rel=h
    pu=[u[:i],u[j:]];pv=[v[:k],v[k+0:k]+v[l:]]; B=u[i:j];B2=v[k:l]
    assert verify(pu,[B],pv,[B2])
    U0=build(pu,[B],0);V0=build(pv,[B2],0)
    ss=[den(build(pu,[B],t))[1 if u[-1]=='R' else 0] for t in range(5)]
    return B,B2,rel,w2cf(U0),w2cf(V0),U0==V0,ss
if __name__=="__main__":
    for l in open(sys.argv[1]):
        t=l.split(' ',3)
        if t[3].strip()=='None': continue
        h=ast.literal_eval(t[3])
        B,B2,rel,c0,d0,same,ss=show_p1(h)
        print(t[0],t[1],t[2],'B=',B,'B*=',B2,rel,'base',c0,d0,'identique' if same else '', 's_t=',ss,[sympy.factorint(x) for x in ss[:3]])
