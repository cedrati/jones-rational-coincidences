from ql import *
from math import gcd
from collections import defaultdict
# data SS classes (one rep per {a,-1/a}) -> orbit pairs
def orb(a,s):
    a%=s
    if s==1: return 0
    i=pow(a,-1,s); return min(a,s-a,i,s-i)
dS=set()
for L in open('research/2-composite-denominators/eq12000.txt'):
    t=list(map(int,L.split())); s=t[0]
    if s>200: break
    xs=[orb(x,s) for x in t[1:]]
    for i in xs:
        for j in xs:
            if i!=j: dS.add((s,min(i,j),max(i,j)))
def frac(X,a,s):
    ai=pow(a,-1,s); b=(a*ai-1)//s
    return {'A':(-s,a),'B':(-ai,b),'C':(a,s),'D':(b,ai)}[X]
res=defaultdict(int); bad=[]
for s in range(2,130):
    E={}
    for a in range(1,s):
        if gcd(a,s)!=1: continue
        A,B,C,D,J=entries(a,s)
        E[a]={'A':A,'B':B,'C':C,'D':D}
    for X in 'ABCD':
      for Y in 'ABCD':
        for a in E:
          for b in E:
            for pr in (0,1):
              if a==b and X==Y and not pr: continue
              P=E[a][X]; Q=E[b][Y]; Q=prime(Q) if pr else Q
              if not P or norm(P)!=norm(Q): continue
              (x,d1),(y,d2)=frac(X,a,s),frac(Y,b,s)
              assert abs(d1)==abs(d2)
              d=abs(d1)
              if d<=1: res['denominator 1']+=1; continue
              ox,oy=orb(x,d),orb(y,d)
              if ox==oy: res['trivial']+=1
              elif (d,min(ox,oy),max(ox,oy)) in dS: res['SS coincidence of data']+=1
              else: res['OTHER']+=1; bad.append((X,Y,pr,s,a,b))
print(dict(res)); print(bad[:10])
