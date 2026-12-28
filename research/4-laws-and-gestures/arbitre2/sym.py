# Symbolic verification (own code) of the digit families, exponents as independent symbols.
import sympy as sp
from mylib import S_cf, frac_cf, S as Sex, gcd
q=sp.symbols('q')
def br(Qk): return (Qk-1)/(q-1)          # [k] with Qk = q^k
def Mdig(Qc): return sp.Matrix([[br(Qc),-Qc/q],[1,0]])
def M2pow(Qk): return sp.Matrix([[br(Qk*q),-q*br(Qk)],[br(Qk),-q*br(Qk/q)]])   # valid for all k>=0 (k=0 gives identity)
def S_sym(D):   # D: list of q^{digit} expressions (regular CF of a/s in (0,1))
    r=len(D); M=Mdig(q**2)
    for i,Qc in enumerate(D):
        if i%2==0: M=M*M2pow(Qc/q)
        else: M=M*Mdig(Qc*q**2 if i<r-1 else Qc*q)
    return sp.cancel(sp.together(M[1,0]))
assert sp.simplify(M2pow(q**0)-sp.eye(2))==sp.zeros(2)
# sanity: symbolic with numeric digits equals exact S
import random
for _ in range(30):
    A=[random.randint(1,5) for _ in range(random.randint(1,7))]
    if A[-1]==1: A[-1]=2
    e=sp.Poly(sp.expand(S_sym([q**a for a in A])),q); x=frac_cf(A)
    assert [int(c) for c in reversed(e.all_coeffs())]==[int(c) for c in Sex(x.numerator,x.denominator).coeffs()], A
print('symbolic engine sanity OK (30 random CFs)')
# also: trailing digit 1 equivalent to merging (robustness)
A=[3,1,4,1]; B=[3,1,5]
print('trailing-1 robustness:', sp.simplify(S_sym([q**a for a in A])-S_sym([q**a for a in B]))==0)
P,M,Y,T=sp.symbols('P M Y T',positive=True)
def check(name,Ld,Rd):
    d=sp.simplify(S_sym(Ld)-S_sym(Rd)); print(name,'identity:',d==0)
check('ThB- [p+1,p-2,1,m,p]~[p-1,1,m,p+1,p-1]',[P*q,P/q**2,q,M,P],[P/q,q,M,P*q,P/q])
check('ThB+ [p+1,p-1,m,1,p-1]~[p,m,1,p,p-1]',[P*q,P/q,M,q,P/q],[P,M,q,P,P/q])
check('famC [y+3,y,t,1,y-1,1,y+1]~[y,1,y+1,t,1,y+2,y]',[Y*q**3,Y,T,q,Y/q,q,Y*q],[Y,q,Y*q,T,q,Y*q**2,Y])
check('fam7coord [4,1,2,m,3,2]~[3,2,m,4,1,2]',[q**4,q,q**2,M,q**3,q**2],[q**3,q**2,M,q**4,q,q**2])
fams={7:[([3,2,1,1,1,1,4],2,[2,3,1,1,3,1,2],2),([1,1,2,1,1,1,1,1,4],4,[1,1,1,3,1,1,1,1,3],5),([1,1,3,1,2,1,4],3,[1,1,1,4,1,2,3],4),([3,1,1,1,2,1,4],3,[2,2,1,1,4,1,2],3)],
 11:[([5,2,1,1,1,1,3],2,[2,1,3,1,1,4,2],3),([2,1,2,1,1,2,5],4,[2,4,1,1,2,1,3],3),([5,1,1,1,3,1,2],3,[3,1,1,1,1,5,2],4),([5,1,1,1,2,1,3],3,[2,1,2,1,1,5,2],4),
     ([5,2,1,1,3,2,2],2,[4,2,2,1,1,4,2],3),([5,1,1,1,4,2,2],3,[4,2,1,1,1,5,2],4)]}
for L,FL in fams.items():
    for u,i,v,j in FL:
        Ld=[q**a for a in u]; Ld[i]=Ld[i]*T; Rd=[q**a for a in v]; Rd[j]=Rd[j]*T
        ok=sp.simplify(S_sym(Ld)-S_sym(Rd))==0
        # s, a, b as functions of t (linear), nontriviality for all t
        def at(w,k,t): w=list(w); w[k]+=t; x=frac_cf(w); return x.numerator,x.denominator
        (a0,s0),(a1,s1)=at(u,i,0),at(u,i,1); (b0,s0b),(b1,s1b)=at(v,j,0),at(v,j,1)
        assert s0==s0b and s1==s1b
        t=sp.symbols('t'); s=(s1-s0)*t+s0; a=(a1-a0)*t+a0; b=(b1-b0)*t+b0
        for tt in (2,5,9):
            assert at(u,i,tt)==(a.subs(t,tt),s.subs(t,tt)) and at(v,j,tt)[0]==b.subs(t,tt)
        alpha=s1-s0; beta=s0
        # alpha^2*(ab+1) == K (mod s) with K = alpha^2*(a b+1) at t=-beta/alpha
        K=sp.nsimplify(alpha**2*(a*b+1).subs(t,sp.Rational(-beta,alpha)))
        g=gcd(alpha,L) 
        # numeric nontriviality on many t, and divisibility argument
        bad=[tt for tt in range(0,400) if (a.subs(t,tt)*b.subs(t,tt)+1)%s.subs(t,tt)==0 or (a-b).subs(t,tt)%s.subs(t,tt)==0]
        print(f'L={L} {u} slot{i} ~ {v} slot{j}: identity {ok}; s={sp.factor(s)}; q=s/L={sp.expand(s/L)}; alpha^2(ab+1) mod s = const {K}; trivial t<400: {bad}')
