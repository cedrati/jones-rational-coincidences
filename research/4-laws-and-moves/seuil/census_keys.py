import gzip
from math import gcd
from sig2 import evencf_minus
def sigma(p,q): return -sum(1 if v>0 else -1 for v in evencf_minus(p,q))
def cfd(p,q):
    r=[]
    while q:r.append(p//q);p,q=q,p%q
    return r
def key(p,q):
    q%=p; a=cfd(p,q); alt=sum(v*(-1)**i for i,v in enumerate(a))
    return (sum(a), q+pow(q,-1,p), alt-2-(1 if len(a)%2 else -1)-3*sigma(p,q))
def pairs(path='/home/claude/jones/census/coincidences.txt.gz'):
    for line in gzip.open(path,'rt'):
        v=list(map(int,line.split()));p=v[0];qs=v[1:]
        for i in range(len(qs)):
            for j in range(i+1,len(qs)): yield p,qs[i],qs[j]
if __name__=="__main__":
    n=bad=0; same=0
    for p,a,b in pairs():
        n+=1
        ka=key(p,a); kb=key(p,b)   # negative q = mirror: key(p,-q) computed with q%p
        if ka!=kb: bad+=1; print("FAIL",p,a,b,ka,kb)
    print(n,"pairs, failures",bad)
