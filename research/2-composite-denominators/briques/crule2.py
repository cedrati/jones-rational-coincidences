import ast
from lib import *
from fractions import Fraction
from collections import Counter
def cf2frac(cf):
    x=Fraction(0)
    for a in reversed(cf): x=1/(a+x)
    return x
def c(X): x=1-cf2frac(X); return rcf(x.numerator,x.denominator)
st=Counter(); ex=[]
for line in open('fam1_all.txt'):
    t=line.split(None,4)
    if t[3]=='0': continue
    s,a,b=map(int,t[:3])
    # look over all hits? only first stored; recompute rule on u with slot i
    u,i,v,j=ast.literal_eval(t[4])
    A=u[:i]; B=u[i+1:]; m=u[i]
    w=(c(B) if B else [])+[m]+(c(A) if A else [])
    y=cf2frac(w)
    ok = y.denominator==s and (y.numerator-b)%s==0 or y.denominator==s and (y.numerator*b+1)%s==0
    # also allow rule applied the other way (from v)
    A2=v[:j]; B2=v[j+1:]; w2=(c(B2) if B2 else [])+[v[j]]+(c(A2) if A2 else []); y2=cf2frac(w2)
    ok2 = y2.denominator==s and ((y2.numerator-a)%s==0 or (y2.numerator*a+1)%s==0)
    st[(ok,ok2)]+=1
    if not ok and not ok2 and len(ex)<8: ex.append((s,a,b,u,i,v,j))
print(st); 
for e in ex: print(e)
