import sys, ast
from sympy import isprime
from collections import Counter, defaultdict
def cont(cf):
    K0,K1=1,cf[0]
    for c in cf[1:]: K0,K1=K1,c*K1+K0
    return K1
def bump(cf,i,t): c=list(cf); c[i]+=t; return c
L=int(sys.argv[1])
fams=defaultdict(set)   # key: step (Delta/L) -> set of (q mod step, normalized family)
cover=defaultdict(list)
for line in open('research/2-composite-denominators/briques/fam1_all.txt'):
    parts=line.split(maxsplit=4)
    s=int(parts[0])
    if s%L or not isprime(s//L) or s//L==L: continue
    q=s//L
    if len(parts)<5: cover[q].append(None); continue
    u,i,v,j=ast.literal_eval(parts[4])
    D=cont(bump(u,i,1))-cont(u)
    if D%L: cover[q].append(('nonL',D)); continue
    step=D//L
    # minimal t0: back off the slot while entries stay >=1
    t0=min(u[i],v[j])-1
    base=(bump(u,i,-t0),i,bump(v,j,-t0),j)
    cover[q].append((step,q%step if step else q,str(base)))
# for each q, smallest step family
best=Counter(); ex={}
for q,lst in sorted(cover.items()):
    st=[x for x in lst if x and x[0]!='nonL']
    if not st: best[('none',q%L)]+=1; continue
    m=min(st,key=lambda x:x[0])
    k=(m[0],m[1]); best[k]+=1; ex.setdefault(k,(q,m[2]))
for k,v in sorted(best.items(),key=lambda kv:-kv[1])[:30]: print(k,v,ex.get(k))
