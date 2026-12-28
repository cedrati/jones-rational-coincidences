from jl import *
def ded_fast(q,p):
    # s(q,p) exact via reciprocity
    q%=p
    if q==0 or p==1: return Fraction(0)
    return Fraction(p*p+q*q+1,12*p*q)-Fraction(1,4)-ded_fast(p,q)
def evencf(p,q):
    # p odd; make q even in (-p,p)
    q%=p
    if q%2: q-=p
    out=[];x,y=p,q   # x/y
    while y:
        # x/y = 2c + r/y, choose 2c nearest with |r|<|y|
        c2=2*round(Fraction(x,y)/2)
        r=x-c2*y
        out.append(c2//2); x,y=y,r
    return out
def sig_cf(p,q,mode):
    c=evencf(p,q)
    sg=lambda v:1 if v>0 else -1
    if mode==0: return sum(sg(c[i]) for i in range(0,len(c),2))
    if mode==1: return sum(sg(c[i]) for i in range(1,len(c),2))
    if mode==2: return sum(sg(v) for v in c)
if __name__=="__main__":
    bad=[0,0,0,0,0,0];n=0
    for p in range(3,200,2):
        for q in range(1,p):
            if gcd(p,q)!=1: continue
            n+=1
            assert ded_fast(q,p)==ded(q,p)
            m=murasugi_sig(p,q)
            for mode in range(3):
                if sig_cf(p,q,mode)!=m: bad[mode]+=1
                if -sig_cf(p,q,mode)!=m: bad[mode+3]+=1
    print(n,bad)
