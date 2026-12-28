"""Families with direction vectors: <=2 digits per side, coefficients +-1 (both CF writings).
Twins checked exactly (exact invariants then exact Jones) for t=1..4."""
import sys, pickle, itertools
from fam import val, cfd, twins, JC
from census_keys import pairs
def dirs(n):
    out=[]
    for i in range(n):
        for s in (1,-1): out.append(((i,s),))
    for i,j in itertools.combinations(range(n),2):
        for s in (1,-1):
            for s2 in (1,-1): out.append(((i,s),(j,s2)))
    return out
def shift(A,d,t):
    A2=list(A)
    for i,s in d: A2[i]+=s*t
    return A2 if min(A2)>=1 else None
def table(A):
    T={}
    for d in dirs(len(A)):
        vs=[]
        for t in (1,2):
            A2=shift(A,d,t)
            if A2 is None: break
            vs.append(val(A2))
        if len(vs)==2: T.setdefault((vs[0][0],vs[1][0]),[]).append(d)
    return T
def writings(A): return [A, A[:-1]+[A[-1]-1,1]]
def families(p,q1,q2,T=4,first=True):
    out=[]
    for A in writings(cfd(p,q1)):
        TA=table(A)
        for B in writings(cfd(p,q2)):
            TB=table(B)
            for k in TA.keys()&TB.keys():
                if k[0]%2==0: continue
                for da in TA[k]:
                    for db in TB[k]:
                        ok=True
                        for t in range(1,T+1):
                            A2=shift(A,da,t);B2=shift(B,db,t)
                            if A2 is None or B2 is None: ok=False;break
                            (pa,qa),(pb,qb)=val(A2),val(B2)
                            if pa!=pb or not twins(pa,qa,qb): ok=False;break
                        if ok:
                            out.append((tuple(A),tuple(B),da,db))
                            if first: return out
    return out
if __name__=="__main__":
    lo,hi=int(sys.argv[1]),int(sys.argv[2]); res=[]
    for p,a,b in pairs():
        if not(lo<=p<hi): continue
        res.append(((p,a,b),families(p,a%p,b%p)))
        if len(JC)>100000: JC.clear()
    pickle.dump(res,open(f'fam2_{lo}_{hi}.pkl','wb'))
    print(lo,hi,"pairs",len(res),"in family",sum(1 for _,f in res if f),flush=True)
