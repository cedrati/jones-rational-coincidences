import itertools, sys
from lib import *
from fractions import Fraction
from collections import Counter
exec(open('gen.py').read().split("cls=[")[0].split("from collections import Counter")[1])
def comps(n):  # compositions of n
    if n==0: yield []; return
    for k in range(1,n+1):
        for r in comps(n-k): yield [k]+r
st=Counter(); fails=[]
seen=set()
for tot in range(2,11):
  for u in comps(tot):
    if len(u)<3 or u[-1]==1: continue
    for i in range(1,len(u)-1):
        A=u[:i]; m=u[i]; B=u[i+1:]
        x=cf2frac(u); s=x.denominator; a=x.numerator
        for rule,(FBs,FAs) in (('R1',(forms(comp(B)),forms(comp(A)))),('R2',(forms(B),forms(A)))):
            for FB in FBs:
              for FA in FAs:
                w=FB+[m]+FA; y=cf2frac(w)
                if y.denominator!=s: continue
                b=y.numerator
                triv=(a-b)%s==0 or (a*b+1)%s==0 or (a+b)%s==0 or (a*b-1)%s==0
                if triv: st[(rule,'trivial')]+=1; continue
                Sa=Spoly(a,s); Sb=Spoly(b,s)
                eq='direct' if Sa==Sb else 'rev' if Sa==rev(Sb) else False
                st[(rule,eq)]+=1
                if not eq and len(fails)<12: fails.append((rule,A,m,B,FB,FA,s,a,b))
print(st)
for f in fails: print(f)
