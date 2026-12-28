# pumping families: u=A B C, v=A' B' C' (letter words), tr M_B = tr M_B', |B|=|B'|;
# raw entry E(A B^t C) satisfies x_{t+2}=tr x_{t+1}-q^{|B|} x_t, so equality of raw entries (up to fixed q^e) at t=0,1 => all t.
import sys
from word import *
def raw(w):
    M=wmat(w); return M[1][0] if w[-1]=='L' else M[1][1]
def lowdeg(p):
    c=p.coeffs(); i=0
    while c[i]==0: i+=1
    return i
def trace(w):
    M=wmat(w); return M[0][0]+M[1][1]
def pumps(s,a,b,maxB=None,verbose=True):
    U=allwords(a,s); V=allwords(b,s)
    res=[]
    trc={}
    def tr(w):
        if w not in trc: trc[w]=tuple(int(c) for c in trace(w).coeffs())
        return trc[w]
    for xa,u in U:
      for xb,v in V:
        if Sword(u)!=Sword(v): continue
        n,m=len(u),len(v)
        # index blocks of v by (len,trace)
        idx={}
        for i in range(m):
          for j in range(i+1,m+1):
            if maxB and j-i>maxB: continue
            idx.setdefault((j-i,tr(v[i:j])),[]).append((i,j))
        for i in range(n):
          for j in range(i+1,n+1):
            if maxB and j-i>maxB: continue
            B=u[i:j]
            for (k,l) in idx.get((j-i,tr(B)),[]):
              u0=u[:i]+u[j:]; v0=v[:k]+v[l:]
              if not u0 or not v0: continue
              if u0[-1]!=u[-1] or v0[-1]!=v[-1]: continue
              ru1,rv1=raw(u),raw(v); ru0,rv0=raw(u0),raw(v0)
              e=lowdeg(ru1)-lowdeg(rv1)
              e0=lowdeg(ru0)-lowdeg(rv0)
              if e!=e0: continue
              # check raw_u = q^e raw_v at t=0,1
              def sh(p,e): return p*fmpz_poly([0]*e+[1]) if e>=0 else None
              ok = (ru1==sh(rv1,e) and ru0==sh(rv0,e)) if e>=0 else (rv1==sh(ru1,-e) and rv0==sh(ru0,-e))
              if ok:
                # sanity t=2
                u2=u[:j]+B+u[j:]; v2=v[:l]+v[k:l]+v[l:]
                assert Sword(u2)==Sword(v2)
                res.append((xa,u,(i,j),xb,v,(k,l)))
    return res
if __name__=="__main__":
    s,a,b=map(int,sys.argv[1:4])
    r=pumps(s,a,b)
    print(len(r))
    for x in r[:20]: print(x)
