# reproduce the 'G' grouping of note42_seuil/an.py (p=m*n, gcd(m,n)=1, m,n not necessarily prime)
from math import gcd
from collections import defaultdict
B=[];A=[]
for l in open('/home/claude/jones/twins/finer/finer_results.txt'):
    a,b=l.split('|');p,q1,q2=map(int,a.split());o=b.split()
    bl=len(o)==2 and not o[1].startswith('same') and o[1]!='-'
    m=p//gcd(p,q2-q1);n=p//gcd(p,q1*q2-1);t=(p,min(m,n),max(m,n),q1,q2);A.append(t)
    if bl:B.append(t)
bs=set(B);G=defaultdict(lambda:[0,0])
for t in A:
    p,m,n,a,b=t
    if p==m*n and gcd(m,n)==1:G[m][0]+=1;G[m][1]+=t in bs
print('m=17:',G[17]); print('m>=23 total:',[sum(G[k][i] for k in G if k>=23) for i in (0,1)])
print('m in 5..19 (m!=17) total:',[sum(G[k][i] for k in G if 5<=k<=19 and k!=17) for i in (0,1)])
print('all blocked',len(B))
