# Independent library (arbitre2). Exact polynomials with python-flint.
from flint import fmpz_poly
from fractions import Fraction
from math import gcd
X=fmpz_poly([0,1])
def qint(k):  # [k]_q, k>=0
    return fmpz_poly([1]*k) if k>0 else fmpz_poly([])
def mat_mul(A,B):
    return (A[0]*B[0]+A[1]*B[2],A[0]*B[1]+A[1]*B[3],A[2]*B[0]+A[3]*B[2],A[2]*B[1]+A[3]*B[3])
def Mdig(c): return (qint(c),-X**(c-1),fmpz_poly([1]),fmpz_poly([]))
# ---------- S by the definition (naive negative CF of x = a/s + 1), for validation ----------
def negcf(n,d):
    out=[]
    while d:
        c=-((-n)//d); out.append(c); n,d=d,c*d-n
    return out
def S_naive(a,s):
    a%=s; cf=negcf(a+s,s); K=cf[1:]
    M=(fmpz_poly([1]),fmpz_poly([]),fmpz_poly([]),fmpz_poly([1]))
    for c in cf: M=mat_mul(M,Mdig(c))
    return M[2]
# ---------- S fast via regular CF (my own conversion: 1+[0;a1..ar] -> 2, 2^(a1-1), a2+2, 2^(a3-1), ..., last even: a_r+1) ----------
def rcf(n,d):
    out=[]
    while d: out.append(n//d); n,d=d,n%d
    return out
def M2pow(k):
    if k==0: return (fmpz_poly([1]),fmpz_poly([]),fmpz_poly([]),fmpz_poly([1]))
    return (qint(k+1),-X*qint(k),qint(k),-X*qint(k-1))
def S_cf(A):  # A = regular CF digits of a/s in (0,1) (partial quotients of s/a), any digits >=1
    r=len(A); M=Mdig(2)
    for i,c in enumerate(A):
        if i%2==0: M=mat_mul(M,M2pow(c-1))
        else: M=mat_mul(M,Mdig(c+2 if i<r-1 else c+1))
    return M[2]
def S(a,s): return S_cf(rcf(s,a%s))
def frac_cf(A):  # value of [0;A] as Fraction
    x=Fraction(0)
    for c in reversed(A): x=1/(c+x)
    return x
# ---------- Jones: note A model ----------
# u*rho(T) = diag(u^2,1);  u*(u^2-1)*rho(S) = [[u^2,u^2],[-(u^4-u^2+1),-u^2]]
U=X
NS=fmpz_poly([1,0,-1,0,1])
RS=(U**2,U**2,-NS,-U**2)
RT=(U**2,fmpz_poly([]),fmpz_poly([]),fmpz_poly([1]))
def sl2_word(g):
    """write g=(a,b,c,d) in SL2(Z) as +-word in S,T: returns list of ('T',k) / ('S',1) with g = sign * product"""
    a,b,c,d=g; word=[]
    # left-reduce: g = T^k * S * g'  ...  use Euclid on first column
    while c!=0:
        k=a//c
        word.append(('T',k)); a,b=a-k*c,b-k*d      # g = T^k g1
        word.append(('S',1)); a,b,c,d=c,d,-a,-b    # g1 = S g2 with g2 = S^-1 g1 = [[c,d],[-a,-b]]
    # now g = [[a,b],[0,d]] with a=d=+-1
    sign=a
    word.append(('T',b*a))   # [[a,b],[0,a]] = a*T^(b/a)
    return sign,word
def rho_word(g):
    """returns (P matrix polys, e_u, k) such that rho(g) = sign * u^-e (u^2-1)^-k * P"""
    sign,word=sl2_word(g)
    P=(fmpz_poly([1]),fmpz_poly([]),fmpz_poly([]),fmpz_poly([1])); e=0; k=0
    for typ,n in word:
        if typ=='S': P=mat_mul(P,RS); e+=1; k+=1
        else:
            if n>=0: P=mat_mul(P,(U**(2*n),fmpz_poly([]),fmpz_poly([]),fmpz_poly([1]))); e+=n
            else: P=mat_mul(P,(fmpz_poly([1]),fmpz_poly([]),fmpz_poly([]),U**(-2*n))); e+=-n
    return sign,P,e,k
def normalize(P):
    """strip powers of u, fix sign so that value at 1 >0 ; return coefficient tuple"""
    c=[int(x) for x in P.coeffs()]
    while c and c[0]==0: c.pop(0)
    if sum(c)<0: c=[-x for x in c]
    return tuple(c)
def J_noteA(p,q):
    """Jones of knot p/q (note A): g=[[-q,*],[p,d]]; J = -delta a' ; up to unit; returns (normalized tuple, exact laurent (coeffs, lowexp))"""
    q%=p; d=(-pow(q,-1,p))%p
    b=(-q*d-1)//p; assert -q*d-b*p==1
    sign,P,e,k=rho_word((-q,b,p,d))
    a22=P[3]   # rho(g)_22 = sign*u^-e (u^2-1)^-k a22 ; J=-delta*that = -sign*u^(-e-1)(u^2-1)^(1-k) a22
    den=fmpz_poly([-1,0,1])**(k-1) if k>=1 else None
    if k>=1:
        Q,R=divmod(a22,den); assert R==0
    else:
        Q=a22*fmpz_poly([-1,0,1])
    Q=-sign*Q
    c=[int(x) for x in Q.coeffs()]
    return c, -e-1   # J = sum c_i u^(i + lowexp)
def Jnorm(p,q):
    c,_=J_noteA(p,q); return normalize(fmpz_poly(c))
# ---------- Kauffman bracket of rational tangle closure (independent method) ----------
def bracket_knot(p,q):
    """<N(T)> for rational tangle of fraction p/q (q mod p chosen in (0,p)); returns Laurent in A as (poly, low)"""
    A=rcf(p,q)  # p/q = [c0;c1..ck]
    # Laurent in A as fmpz_poly with offset: represent with shift variable OFF large
    OFF=4*(sum(A)+4)
    Ap=lambda n: X**(n+OFF)   # A^n times A^OFF (we track a global factor)
    # we keep f0,finf as polys times A^(-OFF*level); simpler: use dict laurent
    def L(d): return d
    def mul(x,y):
        r={}
        for i,a in x.items():
            for j,b in y.items(): r[i+j]=r.get(i+j,0)+a*b
        return {k:v for k,v in r.items() if v}
    def add(x,y):
        r=dict(x)
        for k,v in y.items(): r[k]=r.get(k,0)+v
        return {k:v for k,v in r.items() if v}
    a=lambda n,c=1:{n:c}
    d={2:-1,-2:-1}
    ops=[]
    k=len(A)-1
    for i in range(k,-1,-1):
        ops.append(('H' if (k-i)%2==0 else 'V', A[i])) if False else None
    # sequence from innermost c_k to c0, alternating, last (c0) must be H
    seq=[]
    for idx,i in enumerate(range(k,-1,-1)):
        typ='H' if (k-i)%2==0 else 'V'
        seq.append((i,typ))
    # ensure last op H: typ of i=0 is H iff k even ; if k odd, start types flipped
    if k%2==1: seq=[(i,'V' if t=='H' else 'H') for i,t in seq]
    f0,fi=({0:1},{}) if seq[0][1]=='H' else ({},{0:1})
    for i,typ in seq:
        for _ in range(A[i]):
            if typ=='H': f0,fi=mul(f0,a(-1)),add(mul(f0,a(1)),mul(fi,a(3,-1)))
            else: f0,fi=add(mul(f0,a(-3,-1)),mul(fi,a(-1))),mul(fi,a(1))
    br=add(mul(f0,d),fi)
    return br
def bracket_to_u(br):
    """<K> = A^k sum c_j A^{4j}; Jones up to unit: V(t) ~ sum c_j t^-j ; J(u) ~ V(-u^2) = sum c_j (-1)^j u^{-2j}. return normalized tuple in u"""
    ks=sorted(br); k0=ks[0]
    assert all((x-k0)%4==0 for x in ks)
    terms={}
    for x in ks:
        j=(x-k0)//4; terms[-2*j]=br[x]*(-1)**j
    lo=min(terms); hi=max(terms)
    c=[terms.get(i,0) for i in range(lo,hi+1)]
    return normalize(fmpz_poly(c))
def mirror(t): return normalize(fmpz_poly(list(reversed(t))))
