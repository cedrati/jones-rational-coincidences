from verify import *
import sys
ok=bad=0; out=open(sys.argv[2],'w')
for l in open(sys.argv[1]):
    t=l.split()
    if t[3]=='None': continue
    s,a,b,xa,u,i,B,xb,v,k,B2=t; i=int(i);k=int(k)
    r=verify([u[:i],u[i:]],[B],[v[:k],v[k:]],[B2]); ok+=r; bad+=not r
    if r: out.write("INS "+l)
print('ok',ok,'bad',bad)
