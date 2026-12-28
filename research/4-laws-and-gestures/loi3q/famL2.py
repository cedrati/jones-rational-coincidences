import sys, ast
from sympy import isprime
from collections import defaultdict
def cont(cf):
    K0,K1=1,cf[0]
    for c in cf[1:]: K0,K1=K1,c*K1+K0
    return K1
def bump(cf,i,t): c=list(cf); c[i]+=t; return c
L=int(sys.argv[1]); maxstep=int(sys.argv[2])
F=defaultdict(set)
for line in open('research/2-composite-denominators/briques/fam1_all.txt'):
    parts=line.split(maxsplit=4)
    s=int(parts[0])
    if s%L or len(parts)<5: continue
    u,i,v,j=ast.literal_eval(parts[4])
    D=cont(bump(u,i,1))-cont(u)
    if D%L or D//L>maxstep: continue
    t0=min(u[i],v[j])-1
    bu,bv=bump(u,i,-t0),bump(v,j,-t0)
    q0=cont(bu)//L
    F[(D//L,q0%(D//L))].add((q0,str(bu),i,str(bv),j))
for k in sorted(F):
    ex=sorted(F[k])[:2]
    print(k,len(F[k]),ex)
