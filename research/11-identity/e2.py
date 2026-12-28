from lam import *
js=[l.split() for l in open('/home/claude/note50_doree/js.txt')]
SM=int(sys.argv[1]); out=[]
from collections import Counter
C=Counter()
for _,s,x,y in js:
    s=int(s); x=int(x); y=int(y)
    if s>=SM: continue
    xs=[x%s,(-x)%s,pow(x,-1,s),(-pow(x,-1,s))%s]; ys=[y%s,(-y)%s,pow(y,-1,s),(-pow(y,-1,s))%s]
    found=[]
    for a in set(xs):
        for b in set(ys):
            l=lam_of(s,a,b)
            if l is not None: found.append((a,b,l))
    if not found: C['noexact']+=1; continue
    for a,b,l in found:
        d=abs(a-b)
        if d>400: C['bigd']+=1; out.append((s,a,b,d,None)); continue
        ids=ident(l,d)
        cs=set(c for c,_ in ids)
        tags=[]
        for nm,v in [('s',s),('a',a),('b',b),('ai',pow(a,-1,s)),('bi',pow(b,-1,s))]:
            vv=v%d if d>1 else 0
            if any((c-vv)%d==0 or (c+vv)%d==0 or (gcd(vv,d)==1 and ((c*vv-1)%d==0 or (c*vv+1)%d==0)) for c in cs): tags.append(nm)
        C[('id' if ids else 'noid', 's' in tags)]+=1
        out.append((s,a,b,d,ids,tags))
print(C)
pickle.dump(out,open('e2_%d.pkl'%SM,'wb'))
