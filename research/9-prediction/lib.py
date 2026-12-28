"""Exact tools: coset graph of Gamma0(N) on P^1(Z/N), path counts, cohomology coordinates, involutions.
All integer arithmetic. Read-only use of /home/claude/jones."""
from math import gcd
from fractions import Fraction as Fr
import flint

def word(x):
    """x = +-T^k1 S T^k2 S ... T^last (same decomposition as obstruction.cpp up to choice of quotients)"""
    a,b,c,d=x;w=[]
    while c:
        k=a//c;w.append(k);a,b=a-k*c,b-k*d;a,b,c,d=c,d,-a,-b
    return w+[a*b]

class X0:
    """Right PSL2(Z)-set P^1(Z/N) = Gamma0(N)\\SL2(Z), base point (0:1)."""
    def __init__(s,N):
        s.N=N;U=[l for l in range(1,N) if gcd(l,N)==1] if N>1 else [0]
        s.U=U;s.idx={};s.pts=[]
        k=s.can(0,1);s.idx[k]=0;s.pts.append(k);i=0
        while i<len(s.pts):
            c,d=s.pts[i];i+=1
            for k in(s.can(d%N,(-c)%N),s.can(c,(c+d)%N)):
                if k not in s.idx:s.idx[k]=len(s.pts);s.pts.append(k)
        m=len(s.pts);s.m=m
        s.S=[s.id(d,-c) for (c,d) in s.pts];s.T=[s.id(c,c+d) for (c,d) in s.pts]
        s.Ti=[0]*m
        for i,j in enumerate(s.T):s.Ti[j]=i
        # cusps = T-orbits (faces)
        F=[-1]*m;nf=0
        for i in range(m):
            if F[i]<0:
                x=i
                while F[x]<0:F[x]=nf;x=s.T[x]
                nf+=1
        s.F=F;s.nf=nf
        # cusp graph: oriented edges x (x != xS) from F[x] to F[xS]; spanning tree by BFS
        par=[None]*nf;seen=[False]*nf;seen[F[0]]=True;order=[F[0]];tree=set()
        mem=[[] for _ in range(nf)]
        for i in range(m):mem[F[i]].append(i)
        q=[F[0]]
        while q:
            A=q.pop(0)
            for x in mem[A]:
                y=s.S[x]
                if y==x:continue
                B=F[y]
                if not seen[B]:seen[B]=True;par[B]=x;tree.add(x);tree.add(y);q.append(B);order.append(B)
        assert all(seen)
        s.order=order;s.par=par
        # non-tree edges, one orientation each
        s.cyc=[x for x in range(m) if s.S[x]!=x and x not in tree and x<s.S[x]]
        s.mem=mem
        e2=sum(1 for x in range(m) if s.S[x]==x)
        st=[s.T[s.S[x]] for x in range(m)]  # ST
        e3=sum(1 for x in range(m) if st[x]==x)
        s.e2,s.e3=e2,e3
        g=1+Fr(m,12)-Fr(e2,4)-Fr(e3,3)-Fr(nf,2);assert g.denominator==1;s.g=int(g)
    def can(s,c,d):
        N=s.N;return min(((l*c)%N,(l*d)%N) for l in s.U)
    def id(s,c,d):return s.idx[s.can(c%s.N,d%s.N)]
    def walk(s,x,start,f,sign):
        cur=start;w=word(x)
        for j,k in enumerate(w):
            if k>0:
                for _ in range(k):f[cur]+=sign;cur=s.T[cur]
            else:
                for _ in range(-k):cur=s.Ti[cur];f[cur]-=sign
            if j<len(w)-1:f[cur]+=sign;cur=s.S[cur]
        return cur
    def coords(s,f):
        """values of the fundamental weights (cycles of the cusp graph) on the count vector f"""
        S=s.S;F=s.F;Nn=[None]*s.nf;Nn[s.order[0]]=0
        for B in s.order[1:]:
            x=s.par[B];Nn[B]=Nn[F[x]]+(f[x]-f[S[x]])
        return [Nn[F[x]]+(f[x]-f[S[x]])-Nn[F[S[x]]] for x in s.cyc]
    def cls(s,x,start=0):
        """coordinates of the homology class of x (a loop at `start`)"""
        f=[0]*s.m;e=s.walk(x,start,f,1);assert e==start,'not a loop';return s.coords(f)
    def gens(s):
        """Schreier generators of Gamma0(N) (as matrices) from a BFS spanning tree of the coset graph"""
        m=s.m;rep=[None]*m;rep[0]=(1,0,0,1);q=[0];G=[];Sm=(0,-1,1,0);Tm=(1,1,0,1)
        while q:
            i=q.pop(0)
            for M,nx in((Sm,s.S),(Tm,s.T)):
                j=nx[i];y=mul(rep[i],M)
                if rep[j] is None:rep[j]=y;q.append(j)
                else:G.append(mul(y,inv(rep[j])))
        s.rep=rep;return G

def mul(x,y):return (x[0]*y[0]+x[1]*y[2],x[0]*y[1]+x[1]*y[3],x[2]*y[0]+x[3]*y[2],x[2]*y[1]+x[3]*y[3])
def inv(x):a,b,c,d=x;det=a*d-b*c;return (d*det,-b*det,-c*det,a*det)  # det=+-1
def rank(rows):
    if not rows:return 0
    return flint.fmpq_mat(rows).rank()
