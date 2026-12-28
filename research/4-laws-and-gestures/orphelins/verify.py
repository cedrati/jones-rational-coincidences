# exact verification of pumping families u(t)=A B1^t C1 B2^t C2 ..., recurrence argument
from word import *
from flint import fmpz_poly
def lowdeg(p):
    c=p.coeffs(); i=0
    while i<len(c) and c[i]==0: i+=1
    return i
def charpoly_key(B):
    M=wmat(B); return (len(B), tuple(int(c) for c in (M[0][0]+M[1][1]).coeffs()))
def build(parts,blocks,t):  # parts: [A0,A1,...,Ak], blocks [B1..Bk]: A0 B1^t A1 B2^t A2 ...
    w=parts[0]
    for B,A in zip(blocks,parts[1:]): w+=B*t+A
    return w
def entry(w,last): M=wmat(w); return M[1][0] if last=='L' else M[1][1]
def verify(pu,bu,pv,bv,tvals=None):
    """returns True if proven: same multiset of (len,trace), E_u(t)=q^e E_v(t) for t=0..2^k-1 with fixed entry;
       entry index fixed by the last letter of the words for t>=1 (must be constant for t>=1)."""
    k=len(bu); assert len(bv)==k
    if sorted(charpoly_key(B) for B in bu)!=sorted(charpoly_key(B) for B in bv): return False
    lu=build(pu,bu,1)[-1]; lv=build(pv,bv,1)[-1]
    if build(pu,bu,2)[-1]!=lu or build(pv,bv,2)[-1]!=lv: return False
    E=None
    for t in range(2**k):
        a=entry(build(pu,bu,t),lu); b=entry(build(pv,bv,t),lv)
        if a==0 and b==0: continue
        if a==0 or b==0: return False
        e=lowdeg(a)-lowdeg(b)
        if E is None: E=e
        if e!=E: return False
        if (e>=0 and a!=b*fmpz_poly([0]*e+[1])) or (e<0 and b!=a*fmpz_poly([0]*(-e)+[1])): return False
    return True
def w2cf(w):
    out=[];prev=None
    for c in w:
        if c==prev: out[-1]+=1
        else: out.append(1); prev=c
    if w[0]=='R': out=[0]+out
    return out
def den(w):
    M=wmat(w); ev=lambda p: int(sum(int(c) for c in p.coeffs()))
    return ev(M[1][0])+0, ev(M[1][1]), ev(M[0][0]), ev(M[0][1])
