exec(open('/home/claude/note42_seuil/conj12.py').read().split("# the published")[0])
from math import gcd
from collections import defaultdict
CYC={2:[1,1],3:[1,1,1],4:[1,0,1],5:[1,1,1,1,1],6:[1,-1,1],8:[1,0,0,0,1],10:[1,-1,1,-1,1],12:[1,0,-1,0,1]}
def red(P,d):           # exact residue of P mod Phi_d (coefficients low->high), monic Phi
    c=CYC[d]; n=len(c)-1; P=list(P)
    for i in range(len(P)-1,n-1,-1):
        t=P[i]
        if t:
            for j in range(n+1): P[i-n+j]-=t*c[j]
    return tuple(P[:n]+[0]*(n-len(P[:n])))
def Nd(a,s):
    n=-1;x,y=s,a
    while y:n+=x//y;x,y=y,x%y
    return n
import sys
B=int(sys.argv[1])
stats=defaultdict(lambda:[0,0])   # key (d, test) -> [pairs, pairs with equal residue]
for s in range(3,B):
    rows=[]
    for a in range(1,s):
        if gcd(a,s)!=1: continue
        ai=pow(a,-1,s)
        if a>(s-ai)%s: continue
        P=RS(a+s,s)[1]; rows.append((a,Nd(a,s),ai-a,{d:red(P,d) for d in CYC}))
    for i in range(len(rows)):
        for j in range(i):
            a,N1,t1,R1=rows[i]; b,N2,t2,R2=rows[j]
            for d in CYC:
                for name,cond in (('same N',N1==N2),('same N and a*-a',N1==N2 and t1==t2),('same N mod 2d',(N1-N2)%(2*d)==0),('same N mod 2d, a*-a mod 2d',(N1-N2)%(2*d)==0 and (t1-t2)%(2*d)==0)):
                    if cond:
                        k=stats[(d,name)]; k[0]+=1; k[1]+= R1==R2
for d in CYC:
    print('Phi_%d:'%d, '  '.join('%s: %d/%d'%(n,stats[(d,n)][1],stats[(d,n)][0]) for n in ('same N','same N and a*-a','same N mod 2d','same N mod 2d, a*-a mod 2d')))
