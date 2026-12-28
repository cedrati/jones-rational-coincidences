# fast version: hash by evaluation mod P at 2 points, exact verification of hits
import sys, time
from word import *
import pump2
P=(1<<61)-1; PTS=(1234567890123,987654321987)
def mm(A,B):
    return (( A[0]*B[0]+A[1]*B[2])%P,(A[0]*B[1]+A[1]*B[3])%P,(A[2]*B[0]+A[3]*B[2])%P,(A[2]*B[1]+A[3]*B[3])%P)
def lets(x): return {'R':(x,1,0,1),'L':(x,0,x,1)}
ID=(1,0,0,1)
def prep(w):
    out=[]
    for x in PTS:
        Lt=lets(x); n=len(w)
        pre=[ID]
        for c in w: pre.append(mm(pre[-1],Lt[c]))
        suf=[ID]*(n+1)
        for k in range(n-1,-1,-1): suf[k]=mm(Lt[w[k]],suf[k+1])
        out.append((pre,suf,Lt))
    D={}
    n=len(w)
    for i in range(n):
        Ms=[ID,ID]
        for j in range(i+1,n+1):
            key=[j-i]
            for e in range(2):
                Ms[e]=mm(Ms[e],out[e][2][w[j-1]]); key.append((Ms[e][0]+Ms[e][3])%P)
            D.setdefault(tuple(key),[]).append((i,j))
    return out,D
def ent(M,last): return M[2] if last=='L' else M[3]
def search(s,a,b):
    U=allwords(a,s); V=allwords(b,s)
    PV={v:prep(v) for _,v in V}
    for xa,u in U:
      Su=Sword(u); pu=None
      for xb,v in V:
        if Sword(v)!=Su: continue
        if pu is None: pu=prep(u)
        eu,ev=pump2.entry(wmat(u),u[-1]),pump2.entry(wmat(v),v[-1])
        e=pump2.lowdeg(eu)-pump2.lowdeg(ev)
        pv=PV[v]
        for kk,lst in pu[1].items():
          l2=pv[1].get(kk)
          if not l2: continue
          for (i,j) in lst:
            hu=[ent(mm(pu[0][t][0][i],pu[0][t][1][j]),u[-1]) for t in range(2)]
            for (k,l) in l2:
              ok=True
              for t in range(2):
                hv=ent(mm(pv[0][t][0][k],pv[0][t][1][l]),v[-1])
                if (hu[t]-hv*pow(PTS[t],e,P))%P: ok=False;break
              if not ok: continue
              u0=u[:i]+u[j:]; v0=v[:k]+v[l:]
              a0=pump2.entry(wmat(u0),u[-1]); b0=pump2.entry(wmat(v0),v[-1])
              if (e>=0 and a0==b0*fmpz_poly([0]*e+[1])) or (e<0 and b0==a0*fmpz_poly([0]*(-e)+[1])):
                return (xa,u,i,j,xb,v,k,l,pump2.rel(u[i:j],v[k:l]))
    return None
if __name__=="__main__":
    L=[tuple(map(int,l.split()[:3])) for l in open(sys.argv[1]) if 'None' in l]
    lo,hi=int(sys.argv[2]),int(sys.argv[3])
    out=open(sys.argv[4],'w'); t0=time.time(); n=0
    for s,a,b in L[lo:hi]:
        h=search(s,a,b); n+=bool(h)
        out.write(f"{s} {a} {b} {h}\n"); out.flush()
    print("pairs",hi-lo,"pumped",n,"time",time.time()-t0)
