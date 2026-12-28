# independent checks of Theorems A, B and the coefficient-2 family (pure python exact polys)
from fractions import Fraction
from math import gcd
import sympy as sp
def pmul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return r
def padd(a,b,sg=1):
    r=[0]*max(len(a),len(b))
    for i,x in enumerate(a): r[i]+=x
    for i,x in enumerate(b): r[i]+=sg*x
    while len(r)>1 and r[-1]==0: r.pop()
    return r
def S_of(a,s):  # negative CF of 1+a/s, digit recursion
    r,t=a+s,s; c=[]
    while t:
        k=-(-r//t); c.append(k); r,t=t,k*t-r
    A,B,C,D=[1],[0],[0],[1]
    for k in c:
        qk=[1]*k; mq=[0]*(k-1)+[-1]
        A,B,C,D=padd(pmul(A,qk),B),pmul(A,mq),padd(pmul(C,qk),D),pmul(C,mq)
    return C
def frac(cf):
    x=Fraction(0)
    for a in reversed(cf): x=1/(a+x)
    return x
def S_cf(cf):
    x=frac(cf); return S_of(x.numerator,x.denominator),x.numerator,x.denominator
def qn(n): return [1]*n
bad=0
# Theorem A
for k in range(1,41):
    (Su,a,s),(Sv,b,s2)=S_cf([k+3,k,k+3]),S_cf([k+1,k+4,k+1])
    target=pmul(pmul(pmul([1,-1,1],qn(k+1)),qn(k+2)),qn(k+3))
    triv = a==b or (a*b+1)%s==0
    if not(Su==Sv==target and s==s2==(k+1)*(k+2)*(k+3) and not triv): bad+=1; print("A fail",k)
print("Theorem A numeric k=1..40, failures:",bad)
# Theorem B
bad=0;cnt=0
for p in range(3,16):
    for m in range(1,26):
        for fam,(u,v,Q) in enumerate([([p+1,p-2,1,m,p],[p-1,1,m,p+1,p-1],p*p*(m+1)-1),([p+1,p-1,m,1,p-1],[p,m,1,p,p-1],p*p*(m+1)+1)]):
            (Su,a,s),(Sv,b,s2)=S_cf(u),S_cf(v); cnt+=1
            triv = a==b or (a*b+1)%s==0
            # also the negated/inverted representatives: nontrivial also against -1/b
            if not(Su==Sv and s==s2==p*Q and not triv): bad+=1; print("B fail",fam,p,m,a,b,s)
            if fam==0: ok=(b-a==p*(m+2) or a-b==p*(m+2)) and (a*b+1)==Q*(m*p*p-m*p+p*p-2)
            else: ok=(abs(b-a)==m*p) and (a*b+1)==Q*(m*p*p-m*p+p*p-2*p+2)
            if not ok: bad+=1; print("B factor claim fail",fam,p,m,a,b,b-a,(a*b+1), (a*b+1)/Q)
print("Theorem B numeric p=3..15,m=1..25 cases",cnt,"failures",bad)
# coefficient-2 family 228
u0=[4,1,5,1,2,2];du=[1,1,2,0,1,1];v0=[3,1,6,2,1,2];dv=[1,1,2,1,0,1]
res=[]
for t in range(0,12):
    (Su,a,s),(Sv,b,s2)=S_cf([x+t*d for x,d in zip(u0,du)]),S_cf([x+t*d for x,d in zip(v0,dv)])
    res.append((t,s,s2,Su==Sv,a,b,(a*b+1)%s==0))
print("228 family t=0..11:",[(t,s,e) for t,s,s2,e,a,b,tr in res], "s equal both sides:",all(r[1]==r[2] for r in res))
print(" t=0:",res[0])
# symbolic: own derivation. R=q^{a} symbols; blocks M(2)^k=([k+1],-q[k];[k],-q[k-1]) with X=q^k
q=sp.symbols('q')
def br(X): return (X-1)/(q-1)
def twos(X): return sp.Matrix([[br(X*q),-q*br(X)],[br(X),-q*br(X/q)]])
def Mc(Y): return sp.Matrix([[br(Y),-Y/q],[1,0]])   # Y=q^c
def Ssym(cf): # cf: list of q^{a_i} expressions, regular CF of a/s
    b=list(cf)
    if len(b)%2==0: b[-1]=b[-1]/q; b.append(q)
    M=sp.Matrix([[1+q,-q],[1,0]])
    for i,X in enumerate(b):
        M=M*(twos(X/q) if i%2==0 else Mc(X*q**2))
    return sp.cancel(sp.together(M[1,0]))
# sanity vs numeric
for cf in ([4,2,3,1,2],[3,1,6,2,1,2],[2,5],[7]):
    e=sp.Poly(Ssym([q**a for a in cf]),q).all_coeffs()[::-1]
    assert [int(x) for x in e]==S_cf(cf)[0], cf
K,Pp,Mm=sp.symbols('K P M')
dA=sp.cancel(Ssym([K*q**3,K,K*q**3])-Ssym([K*q,K*q**4,K*q]))
print("Theorem A symbolic difference:",dA)
print("Theorem A closed form:",sp.cancel(Ssym([K*q**3,K,K*q**3])-(q**2-q+1)*br(K*q)*br(K*q**2)*br(K*q**3)))
d1=sp.cancel(Ssym([Pp*q,Pp/q**2,q,Mm,Pp])-Ssym([Pp/q,q,Mm,Pp*q,Pp/q]))
d2=sp.cancel(Ssym([Pp*q,Pp/q,Mm,q,Pp/q])-Ssym([Pp,Mm,q,Pp,Pp/q]))
print("Theorem B symbolic differences:",d1,d2)
X=sp.symbols('X')  # 228 family with X=q^t
d3=sp.cancel(Ssym([q**4*X,q*X,q**5*X**2,q,q**2*X,q**2*X])-Ssym([q**3*X,q*X,q**6*X**2,q**2*X,q,q**2*X]))
print("228 family symbolic difference:",d3)
