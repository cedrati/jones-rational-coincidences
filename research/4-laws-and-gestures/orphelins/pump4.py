# two-block diagonal pumping: u(t)=A B1^t C B2^t D ; E(t) satisfies order-4 recurrence determined by
# the multiset {(len,tr) of B1,B2}; equality E_u = q^e E_v at t=0..3 => all t (PROUVÉ, Cayley-Hamilton on M1 (x) M2).
import sys, time
from word import *
import pump2
P=(1<<61)-1; PTS=(1234567890123,987654321987)
def mm(A,B):
    return (( A[0]*B[0]+A[1]*B[2])%P,(A[0]*B[1]+A[1]*B[3])%P,(A[2]*B[0]+A[3]*B[2])%P,(A[2]*B[1]+A[3]*B[3])%P)
ID=(1,0,0,1)
def prep(w, maxb):
    n=len(w); data=[]
    for x in PTS:
        Lt={'R':(x,1,0,1),'L':(x,0,x,1)}
        Mb={}
        for i in range(n+1):
            M=ID; Mb[(i,i)]=ID
            for j in range(i+1,n+1):
                M=mm(M,Lt[w[j-1]]); Mb[(i,j)]=M
        data.append(Mb)
    tk={}
    for i in range(n):
        for j in range(i+1,min(n,i+maxb)+1):
            tk[(i,j)]=(j-i,)+tuple((data[e][(i,j)][0]+data[e][(i,j)][3])%P for e in range(2))
    D={}
    keys=list(tk.items())
    for (i,j),k1 in keys:
        for (k,l),k2 in keys:
            if k<j: continue
            D.setdefault(tuple(sorted([k1,k2])),[]).append((i,j,k,l))
    return data,D
def E(data,n,i,j,k,l,t,last,e):
    Mb=data[e]
    M=Mb[(0,i)]
    for _ in range(t): M=mm(M,Mb[(i,j)])
    M=mm(M,Mb[(j,k)])
    for _ in range(t): M=mm(M,Mb[(k,l)])
    M=mm(M,Mb[(l,n)])
    return M[2] if last=='L' else M[3]
def build(w,i,j,k,l,t): return w[:i]+w[i:j]*t+w[j:k]+w[k:l]*t+w[l:]
def search(s,a,b,maxb=12):
    U=allwords(a,s); V=allwords(b,s)
    PV={}
    for xa,u in U:
      Su=Sword(u); pu=None
      for xb,v in V:
        if Sword(v)!=Su: continue
        if pu is None: pu=prep(u,maxb)
        if v not in PV: PV[v]=prep(v,maxb)
        pv=PV[v]
        eu,ev=pump2.entry(wmat(u),u[-1]),pump2.entry(wmat(v),v[-1])
        e=pump2.lowdeg(eu)-pump2.lowdeg(ev)
        for kk,lst in pu[1].items():
          l2=pv[1].get(kk)
          if not l2: continue
          for (i,j,k,l) in lst:
            hu={(t,x):E(pu[0],len(u),i,j,k,l,t,u[-1],x) for t in (0,2,3) for x in range(2)}
            for (i2,j2,k2,l2_) in l2:
              ok=True
              for t in (0,2,3):
                for x in range(2):
                  hv=E(pv[0],len(v),i2,j2,k2,l2_,t,v[-1],x)
                  if (hu[(t,x)]-hv*pow(PTS[x],e,P))%P: ok=False;break
                if not ok: break
              if not ok: continue
              good=True
              for t in (0,2,3):
                a0=pump2.entry(wmat(build(u,i,j,k,l,t)),u[-1]); b0=pump2.entry(wmat(build(v,i2,j2,k2,l2_,t)),v[-1])
                if not ((e>=0 and a0==b0*fmpz_poly([0]*e+[1])) or (e<0 and b0==a0*fmpz_poly([0]*(-e)+[1]))): good=False
              if good: return (xa,u,(i,j,k,l),xb,v,(i2,j2,k2,l2_))
    return None
if __name__=="__main__":
    L=[tuple(map(int,l.split()[:3])) for l in open(sys.argv[1])]
    lo,hi=int(sys.argv[2]),int(sys.argv[3]); mb=int(sys.argv[5])
    out=open(sys.argv[4],'w'); t0=time.time(); n=0
    for s,a,b in L[lo:hi]:
        h=search(s,a,b,mb); n+=bool(h)
        out.write(f"{s} {a} {b} {h}\n"); out.flush()
    print("pairs",hi-lo,"pumped2",n,"time",time.time()-t0)
