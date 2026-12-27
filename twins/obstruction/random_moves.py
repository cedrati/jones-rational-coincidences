"""Random moves of Theorems 7.10 and 6.8 of Lawrence-Rosenstein, written only with integer sequences.
The test must never block them.   usage: python3 random_moves.py 40000 20000 > moves.txt ; ./obstruction < moves.txt ; no line may have DIFF twice"""
import sys,random
from math import gcd
random.seed(7);N=int(sys.argv[1]);PM=int(sys.argv[2])
def frac(n):            # n1 - 1/(n2 - 1/(...)), as in the paper
    a,b=n[-1],1
    for k in reversed(n[:-1]):a,b=k*a-b,a
    return a,b
star=lambda n:[-x for x in reversed(n)];neg=lambda n:[-x for x in n];rv=lambda n:n[::-1]
rnd=lambda k,m=4:[random.randint(-m,m) for _ in range(k)]
done=0;cnt=[0,0]
while done<N:
    ty=done%2;k=random.randint(1,3)
    if ty:               # move 2
        n=rnd(random.randint(1,4));A=[];B=[]
        for j in range(k+1):
            e,f=random.choice((rv,list)),random.choice((rv,list));m=random.randint(-5,5)
            if j:d=random.randint(-5,5);A+=[d];B+=[d]
            A+=e(n)+[m]+f(neg(n));B+=e(star(n))+[m]+f(neg(star(n)))
    else:                # move 1: pieces n, n*, (n,m,n), or all palindromes
        n=rnd(random.randint(1,4));P=[]
        pal=random.random()<.3
        for j in range(k+1):
            if pal:h=rnd(random.randint(1,2));x=h+rnd(random.randint(0,1))+rv(h)
            else:
                x=list(n)
                if random.random()<.5:x=n+[random.randint(-4,4)]+n
            if random.random()<.4:x=star(x)
            P.append(x)
        d=[random.randint(-5,5) for _ in range(k)];A=list(P[0]);B=list(P[-1])
        for j in range(k):A+=[d[j]]+P[j+1];B+=[d[k-1-j]]+P[k-1-j]
    (p,q),(r,s)=frac(A),frac(B)
    if p<0:p,q=-p,-q
    if r<0:r,s=-r,-s
    assert p==r,(ty,A,B,p,r)
    if p<49 or p>PM or p%2==0:continue
    q%=p;s%=p
    if q==s or q*s%p==1:continue      # the same knot
    print(p,q,s);done+=1;cnt[ty]+=1
sys.stderr.write(f'{cnt[0]} moves of type 1, {cnt[1]} of type 2\n')
