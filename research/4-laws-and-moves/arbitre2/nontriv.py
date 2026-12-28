# nontriviality for all values of the free digit: s = L*q(t); s | ab+1 impossible if (a b + 1) mod L != 0 for all t mod L (a,b linear in t);
# s | a-b impossible since 0<a,b<s and a(t) != b(t).
from mylib import frac_cf
from fractions import Fraction
def lin(w,k):
    def at(t): ww=list(w); ww[k]+=t; x=frac_cf(ww); return x.numerator,x.denominator
    (a0,s0),(a1,s1)=at(0),at(1)
    for t in (2,7,13): assert at(t)==(a0+(a1-a0)*t,s0+(s1-s0)*t)
    return (a0,a1-a0),(s0,s1-s0)
def test(name,u,i,v,j,L,base=1):
    (a0,da),(s0,ds)=lin(u,i); (b0,db),(s0b,dsb)=lin(v,j); assert (s0,ds)==(s0b,dsb)
    assert s0%L==0 and ds%L==0
    res=[((a0+da*t)*(b0+db*t)+1)%L for t in range(L)]
    eqt=None if da==db else Fraction(b0-a0,da-db)
    ok_ab= all(r!=0 for r in res); ok_eq = (da==db and a0!=b0) or (eqt is not None and (eqt<0 or eqt.denominator!=1))
    print(f'{name}: s={s0}+{ds}t, a={a0}+{da}t, b={b0}+{db}t; (ab+1) mod {L} over t mod {L}: {res} -> s∤ab+1 always: {ok_ab}; a!=b always: {ok_eq}')
fams={7:[([3,2,1,1,1,1,4],2,[2,3,1,1,3,1,2],2),([1,1,2,1,1,1,1,1,4],4,[1,1,1,3,1,1,1,1,3],5),([1,1,3,1,2,1,4],3,[1,1,1,4,1,2,3],4),([3,1,1,1,2,1,4],3,[2,2,1,1,4,1,2],3),
          ([4,1,2,1,3,2],3,[3,2,1,4,1,2],2)],
 11:[([5,2,1,1,1,1,3],2,[2,1,3,1,1,4,2],3),([2,1,2,1,1,2,5],4,[2,4,1,1,2,1,3],3),([5,1,1,1,3,1,2],3,[3,1,1,1,1,5,2],4),([5,1,1,1,2,1,3],3,[2,1,2,1,1,5,2],4),
     ([5,2,1,1,3,2,2],2,[4,2,2,1,1,4,2],3),([5,1,1,1,4,2,2],3,[4,2,1,1,1,5,2],4)]}
for L,F in fams.items():
    for u,i,v,j in F: test(f'L={L} {u}',u,i,v,j,L)
# Theorem B, L=p in {3,4,5}: slot = m (digit index 3 resp. 2 / 2 resp. 1), base m=1
for p in (3,4,5):
    test(f'ThB- p={p}',[p+1,p-2,1,1,p],3,[p-1,1,1,p+1,p-1],2,p)
    test(f'ThB+ p={p}',[p+1,p-1,1,1,p-1],2,[p,1,1,p,p-1],1,p)
for y in (2,3,4,5):
    L=y*y+3*y+1
    test(f'famC y={y} L={L}',[y+3,y,1,1,y-1,1,y+1],2,[y,1,y+1,1,1,y+2,y],3,L)
