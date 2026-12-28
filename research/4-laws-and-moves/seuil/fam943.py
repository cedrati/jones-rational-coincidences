import itertools
from fam import val, cfd, twins
from fam2 import writings
def dirs(n,K=3,C=(1,2)):
    out=[]
    for k in range(1,K+1):
        for pos in itertools.combinations(range(n),k):
            for co in itertools.product([c*s for c in C for s in (1,-1)],repeat=k):
                out.append(tuple(zip(pos,co)))
    return out
def shift(A,d,t):
    A2=list(A)
    for i,s in d: A2[i]+=s*t
    return A2 if min(A2)>=1 else None
def table(A):
    T={}
    for d in dirs(len(A)):
        a1=shift(A,d,1);a2=shift(A,d,2)
        if a1 and a2: T.setdefault((val(a1)[0],val(a2)[0]),[]).append(d)
    return T
def fams(p,q1,q2,T=4):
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
                        if ok: out.append((tuple(A),tuple(B),da,db))
    return out
if __name__=="__main__":
    for q1,q2 in [(173,196),(173,255),(168,332),(173,943-196),(173,943-255)]:
        print(q1,q2,fams(943,q1,q2)[:5],flush=True)
