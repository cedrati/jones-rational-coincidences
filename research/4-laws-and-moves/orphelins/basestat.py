import ast, collections
from lib import rcf, inv
def sw(x): return x[::-1].translate(str.maketrans('LR','RL'))
def rel(B,B2):
    if B2 in {B[r:]+B[:r] for r in range(len(B))}: return 'rot'
    s=sw(B)
    if B2 in {s[r:]+s[:r] for r in range(len(B))}: return 'swrev'
    return 'autre'
def imat(w):
    a,b,c,d=1,0,0,1
    for ch in w:
        if ch=='R': a,b,c,d=a,a+b,c,c+d
        else: a,b,c,d=a+b,b,c+d,d
    return a,b,c,d
def basetype(u0,v0,last_u,last_v):
    Mu,Mv=imat(u0),imat(v0)
    su=Mu[2] if last_u=='L' else Mu[3]; sv=Mv[2] if last_v=='L' else Mv[3]
    if u0==v0: return 'mot identique'
    # trivial pair? numerators: use column
    return 'autre'
c=collections.Counter(); short=collections.Counter()
for l in open('p_all.txt'):
    t=l.split(' ',3)
    if t[3].strip()=='None': continue
    s,a,b=map(int,t[:3])
    xa,u,i,j,xb,v,k,l2,_=ast.literal_eval(t[3])
    r=rel(u[i:j],v[k:l2]); bt='identique' if u[:i]+u[j:]==v[:k]+v[l2:] else 'distinct'
    c[(r,bt)]+=1
    la=min(len(rcf(x,s)) for x in (a,(-inv(a,s))%s)); lb=min(len(rcf(x,s)) for x in (b,(-inv(b,s))%s))
    if max(la,lb)<=6: short[(r,bt)]+=1
print('toutes (pompage t=1):',dict(c)); print('55 courtes:',dict(short))
