# weight space on X = P^1(Z/N), N=b^2: s(xS)=-s(x), sum over each T-orbit = 0. Compare dimension with genus.
from sympy import Matrix
from math import gcd
def P1(N):
    pts=set()
    for c in range(N):
        for d in range(N):
            if gcd(gcd(c,d),N)==1:
                # normalize: smallest representative under unit scaling
                pts.add(min(((u*c)%N,(u*d)%N) for u in range(1,N) if gcd(u,N)==1))
    return sorted(pts)
def run(b):
    N=b*b; X=P1(N); idx={x:i for i,x in enumerate(X)}
    norm=lambda c,d: min(((u*c)%N,(u*d)%N) for u in range(1,N) if gcd(u,N)==1)
    # right action of (c,d) row vector by matrix
    act=lambda x,M: norm(x[0]*M[0][0]+x[1]*M[1][0], x[0]*M[0][1]+x[1]*M[1][1])
    S=((0,-1),(1,0)); T=((1,1),(0,1))
    n=len(X); rows=[]
    for x in X:
        r=[0]*n; r[idx[x]]+=1; r[idx[act(x,S)]]+=1; rows.append(r)
    seen=set()
    for x in X:
        if x in seen: continue
        cyc=[];y=x
        while y not in seen: seen.add(y); cyc.append(y); y=act(y,T)
        r=[0]*n
        for y in cyc: r[idx[y]]+=1
        rows.append(r)
    rk=Matrix(rows).rank()
    return n, n-rk
for b in (3,5,7,11,13):
    print(b, run(b))

def effective(b):
    N=b*b; X=P1(N); idx={x:i for i,x in enumerate(X)}; n=len(X)
    norm=lambda c,d: min(((u*c)%N,(u*d)%N) for u in range(1,N) if gcd(u,N)==1)
    act=lambda x,M: norm(x[0]*M[0][0]+x[1]*M[1][0], x[0]*M[0][1]+x[1]*M[1][1])
    S=((0,-1),(1,0)); T=((1,1),(0,1)); Ti=((1,-1),(0,1))
    Sx=[idx[act(x,S)] for x in X]; Tx=[idx[act(x,T)] for x in X]; Tix=[idx[act(x,Ti)] for x in X]
    # letters: 'S' : f[cur]+=1, cur=S ; 'T': f[cur]+=1, cur=T ; 't' (T^-1): cur=Ti, f[cur]-=1
    def walk(word,start):
        f=[0]*n; cur=start
        for L in word:
            if L=='S': f[cur]+=1; cur=Sx[cur]
            elif L=='T': f[cur]+=1; cur=Tx[cur]
            else: cur=Tix[cur]; f[cur]-=1
        return f,cur
    # BFS spanning tree paths from base 0 using S and T
    path={0:''}; Q=[0]
    while Q:
        x=Q.pop(0)
        for L,nx in (('S',Sx[x]),('T',Tx[x])):
            if nx not in path: path[nx]=path[x]+L; Q.append(nx)
    def inv(word):  # inverse word: S^-1 = SSS, T^-1='t', t^-1='T'
        out=''
        for L in reversed(word): out+={'S':'SSS','T':'t','t':'T'}[L]
        return out
    loops=[]
    for x in range(n):
        for L,nx in (('S',Sx[x]),('T',Tx[x])):
            w=path[x]+L+inv(path[nx]); f,c=walk(w,0); assert c==0; loops.append(f)
    # weight basis
    rows=[]
    for x in range(n):
        r=[0]*n; r[x]+=1; r[Sx[x]]+=1; rows.append(r)
    seen=set()
    for x in range(n):
        if x in seen: continue
        r=[0]*n; y=x
        while y not in seen: seen.add(y); r[y]+=1; y=Tx[y]
        rows.append(r)
    Wb=Matrix(rows).nullspace()
    M=Matrix(loops)*Matrix.hstack(*Wb)
    return len(Wb), M.rank()
for b in (3,5,7,11,13):
    print('b',b,'dim W, effective rank on closed loops:',effective(b))
