import sys, time
from word import *
def key(p): return tuple(int(c) for c in p.coeffs())
I2=[[one,zero],[zero,one]]
def entry(M,last): return M[1][0] if last=='L' else M[1][1]
def blocks(w):
    # dict (len,trace)->list of (i,j); also block matrices
    D={}; mats={}
    for i in range(len(w)):
        M=I2
        for j in range(i+1,len(w)+1):
            M=mul(M,R if w[j-1]=='R' else L)
            D.setdefault((j-i,key(M[0][0]+M[1][1])),[]).append((i,j))
    return D
def lowdeg(p):
    c=p.coeffs(); i=0
    while c[i]==0: i+=1
    return i
def rel(B,B2):
    sw=lambda x:x.translate(str.maketrans('LR','RL'))
    rots=lambda x:{x[k:]+x[:k] for k in range(len(x))}
    if B2 in rots(B): return 'rot'
    if B2 in rots(sw(B[::-1])): return 'swrev'
    return 'other'
def search(s,a,b,first=True):
    U=allwords(a,s); V=allwords(b,s); hits=[]
    BV={}
    for xb,v in V: BV[v]=blocks(v)
    for xa,u in U:
      Su=Sword(u); Bu=None
      for xb,v in V:
        if Sword(v)!=Su: continue
        if Bu is None: Bu=blocks(u)
        eu,ev=entry(wmat(u),u[-1]),entry(wmat(v),v[-1])
        e=lowdeg(eu)-lowdeg(ev)
        for kk,lst in Bu.items():
          for (k,l) in BV[v].get(kk,[]):
            for (i,j) in lst:
              u0=u[:i]+u[j:]; v0=v[:k]+v[l:]
              a0=entry(wmat(u0),u[-1]); b0=entry(wmat(v0),v[-1])
              if (e>=0 and a0==b0*fmpz_poly([0]*e+[1])) or (e<0 and b0==a0*fmpz_poly([0]*(-e)+[1])):
                hits.append((xa,u,i,j,xb,v,k,l,rel(u[i:j],v[k:l])))
                if first: return hits
    return hits
if __name__=="__main__":
    L=[tuple(map(int,l.split()[:3])) for l in open(sys.argv[1]) if 'None' in l]
    lo,hi=int(sys.argv[2]),int(sys.argv[3])
    out=open(sys.argv[4],'w'); t0=time.time(); n=0
    for s,a,b in L[lo:hi]:
        h=search(s,a,b)
        n+=bool(h)
        out.write(f"{s} {a} {b} {h[0] if h else None}\n"); out.flush()
    print("pairs",hi-lo,"pumped",n,"time",time.time()-t0)
