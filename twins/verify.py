"""Exact check (integer matrices, integer Laurent polynomials; nothing modular) of decomposition trees.
Node: L<x|y> leaf, J<x|y>(A B) join, F<x|y>(A) flip.  x,y are integer matrices up to sign.
usage: verify.py constructions.txt.gz            all trees (about 4 minutes)
       verify.py constructions.txt.gz 0 5000     only lines 0..4999
       verify.py constructions.txt.gz selftest   damaged trees must be refused"""
import sys
from functools import lru_cache
sys.setrecursionlimit(5000)
def add(p,q):
    r=dict(p)
    for i,c in q.items():
        r[i]=r.get(i,0)+c
        if not r[i]:del r[i]
    return r
def mul(p,q):
    r={}
    for i,a in p.items():
        for j,b in q.items():r[i+j]=r.get(i+j,0)+a*b
    return {i:c for i,c in r.items() if c}
neg=lambda p:{i:-c for i,c in p.items()}
sh=lambda p,n:{i+n:c for i,c in p.items()}
DL={1:1,-1:-1};D2=mul(DL,DL);K=neg(add(D2,{0:1}))
def rho(m):
    """matrix of m in S,T: T->diag(X,1/X), S->[[1,1],[-(1+d^2),-1]] (scaled by d). returns entries, number of S"""
    a,b,c,d=m;assert a*d-b*c==1
    # m = T^q0 S T^q1 S ... ; S=[[0,-1],[1,0]]
    ops=[]
    while c:
        q=a//c;ops.append(q);a,b=a-q*c,b-q*d   # T^-q m
        a,b,c,d=c,d,-a,-b                      # S^-1 m
    assert a*d==1;last=b*d
    M=[{0:1},{},{},{0:1}]
    for q in ops:
        M=[sh(M[0],q),sh(M[1],-q),sh(M[2],q),sh(M[3],-q)]
        M=[add(M[0],mul(M[1],K)),add(M[0],neg(M[1])),add(M[2],mul(M[3],K)),add(M[2],neg(M[3]))]
    M=[sh(M[0],last),sh(M[1],-last),sh(M[2],last),sh(M[3],-last)]
    return M,len(ops)
rho=lru_cache(200000)(rho)
def up(p,n):
    for _ in range(n):p=mul(p,DL)
    return p
def pm(x,y):return tuple(x)==tuple(y) or tuple(x)==tuple(-t for t in y)
def mm(x,y):return (x[0]*y[0]+x[1]*y[2],x[0]*y[1]+x[1]*y[3],x[2]*y[0]+x[3]*y[2],x[2]*y[1]+x[3]*y[3])
rev=lambda m:(m[3],m[1],m[2],m[0])
def pair(x,y):
    """checks rho(y)=+-D^-1 rho(x) D exactly; returns (num,den) of kappa=y_b/x_b (sign included), scaling d removed"""
    (A,n),(B,k)=rho(x),rho(y)
    if n<k:A=[up(p,k-n) for p in A]
    else:B=[up(p,n-k) for p in B]
    if A[0]==B[0] and A[3]==B[3]:s=1
    elif A[0]==neg(B[0]) and A[3]==neg(B[3]):s=-1;B=[neg(p) for p in B]
    else:raise AssertionError('diagonal')
    assert mul(A[1],A[2])==mul(B[1],B[2]),'product'
    return B[1],A[1]
def tw(x,y):
    """x = T^i y T^j ?"""
    for s in (1,-1):
        if x[2]==s*y[2]:
            c=x[2]
            if c==0:return True
            if (x[0]-s*y[0])%c==0 and (x[3]-s*y[3])%c==0:return True
    return False
st=dict(L=0,J=0,F=0)
def parse(s,i):
    k=s[i];j=s.index('>',i);x,y=[tuple(map(int,t.split(','))) for t in s[i+2:j].split('|')];i=j+1;ch=[]
    if k!='L':
        assert s[i]=='(';i+=1
        while s[i]!=')':n,i=parse(s,i);ch.append(n)
        i+=1
    st[k]+=1
    ka=pair(x,y)
    if k=='L':assert x[2]==0 or tw(y,rev(x)) or tw(y,x)
    elif k=='J':
        a,b=ch   # each child is (x, y, (num,den) of kappa)
        assert pm(mm(a[0],b[0]),x) and pm(mm(a[1],b[1]),y)
        for c in (a,b):assert mul(c[2][0],ka[1])==mul(c[2][1],ka[0]),'kappa'
    else:
        (a,)=ch;assert pm(a[0],x);r=rev(y);assert tw(a[1],r)
    return (x,y,ka),i
def check(l):
    """one line 'p q1 q2 ok flips TREE'; returns (p,q1,q2) or raises"""
    p,q1,q2,_,f,t=l.split();p,q1,q2=int(p),int(q1),int(q2);(x,y,_),e=parse(t,0);assert e==len(t),'trailing text'
    def is_(m,q):  # is m the matrix of the knot p/q (or p/q^-1, the same knot) ?
        c=abs(m[2]);a=m[0]*(1 if m[2]>0 else -1)
        return c==p and ((a+q)%p==0 or (a*q+1)%p==0)
    assert is_(x,q1),'first knot';assert is_(y,q2),'second knot'
    assert (q1-q2)%p and (q1*q2-1)%p,'the two knots are the same'
    return p,q1,q2
def selftest(lines):
    """each line is damaged in several ways; every damaged tree must be refused"""
    import re,random
    random.seed(1);n=bad=0
    for l in lines:
        h,t=l.rsplit(' ',1);nums=[m.span() for m in re.finditer(r'-?\d+',t)];tries=[]
        for a,b in random.sample(nums,min(20,len(nums))):tries.append(h+' '+t[:a]+str(int(t[a:b])+random.choice((-1,1)))+t[b:])
        f=l.split();tries.append(' '.join([f[0],f[1],str(int(f[2])+1)]+f[3:]))
        for x in tries:
            n+=1
            try:check(x)
            except (AssertionError,ZeroDivisionError,RecursionError):continue
            bad+=1;print('NOT REFUSED',x[:200])
    print(n,'damaged trees,',n-bad,'refused');return bad==0
def main():
    if not __debug__:sys.exit('do not run with python -O: the checks are assertions')
    import gzip
    a=sys.argv[1:];f=a[0];L=(gzip.open(f,'rt') if f.endswith('.gz') else open(f)).read().splitlines()
    if a[1:]==['selftest']:sys.exit(0 if selftest(L[::400]) else 1)
    if len(a)==3:L=L[int(a[1]):int(a[2])]
    S={check(l) for l in L};assert len(S)==len(L),'repeated pair'
    print(len(L),'trees verified',st)
if __name__=='__main__':main()
