from ql import *
from math import gcd
from collections import defaultdict
cnt=defaultdict(int); ex={}
for s in range(2,130):
    E={}
    for a in range(1,s):
        if gcd(a,s)!=1: continue
        A,B,C,D,J=entries(a,s)
        E[a]={'A':norm(A),'B':norm(B),'C':norm(C),'D':norm(D),"A'":norm(prime(A)),"B'":norm(prime(B)),"C'":norm(prime(C)),"D'":norm(prime(D))}
    for X in 'ABCD':
        for Y in ['A','B','C','D',"A'","B'","C'","D'"]:
            for a in E:
                for b in E:
                    if a==b and Y==X: continue
                    if E[a][X]==E[b][Y]:
                        cnt[(X,Y)]+=1; ex.setdefault((X,Y),(s,a,b))
for k in sorted(cnt): print(k,cnt[k],'first',ex[k])
