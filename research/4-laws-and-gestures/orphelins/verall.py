from verify import *
import sys
ok=bad=0
out=open('verified_ins_p2.txt','w')
for l in open('rest1_ins.txt'):
    t=l.split()
    if t[3]=='None': continue
    s,a,b,xa,u,i,B,xb,v,k,B2=t; i=int(i);k=int(k)
    r=verify([u[:i],u[i:]],[B],[v[:k],v[k:]],[B2])
    ok+=r; bad+=not r
    if r: out.write(f"INS {s} {a} {b} {xa} {u} {i} {B} {xb} {v} {k} {B2}\n")
print('ins ok',ok,'bad',bad)
ok=bad=0
for l in open('rest1_p2.txt'):
    t=l.split()
    if t[3]=='None': continue
    s,a,b,xa,u=t[:5]; i,j,k,l_=map(int,t[5:9]); xb,v=t[9:11]; i2,j2,k2,l2=map(int,t[11:15])
    r=verify([u[:i],u[j:k],u[l_:]],[u[i:j],u[k:l_]],[v[:i2],v[j2:k2],v[l2:]],[v[i2:j2],v[k2:l2]])
    # note: verify uses t=0..3, words at t=1 equal the original
    ok+=r; bad+=not r
    if r: out.write(f"P2 {l.strip()}\n")
print('p2 ok',ok,'bad',bad)
