import sys; sys.argv=['x']
exec(open('u3.py').read().split("D=defaultdict")[0])
def tolaur(e):
    e=sp.expand(e); d={}
    for term in sp.Add.make_args(e):
        c,pw=term.as_coeff_exponent(u); d[int(pw)]=int(c)
    return d
random.seed(11); res=[]
for it in range(60):
    s=random.randint(2,200); a=random.randint(1,s-1)
    if gcd(a,s)!=1: continue
    g=gam(a,s); t=g[0][0]-g[1][1]
    if abs(t)<3: continue
    p=tolaur(P(g)); T=abs(t)
    xs=[x for x in range(1,T) if gcd(x,T)==1 and norm(Sig(x,T))==norm(p)]
    xj=[x for x in range(1,T) if gcd(x,T)==1 and norm(J(gam(x,T)))==norm(p)]
    # candidate formulas
    (A,B),(C,Dd)=g
    res.append((T, xs[:4], xj[:2], [ (v%T) for v in (A,B,C,Dd)]))
for r in res[:25]: print(r)
