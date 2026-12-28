import pickle
from lib import *
reps=pickle.load(open('reps.pkl','rb'))
def inv(A): (a,b),(c,d)=A; return ((d,-b),(-c,a))
def bar(A): (a,b),(c,d)=A; return ((a,-b),(-c,d))
def tr(A): return A[0][0]+A[1][1]
n=0
from collections import Counter
C=Counter()
for (s,x,y),(g,R) in sorted(reps.items()):
    if g: continue
    trs=[]
    for a,b in R:
        ga=gam(a,s); gb=gam(b,s)
        X=imul(inv(ga),imul(((-1,0),(0,-1)),imul(gb,((1,-1),(0,1)))))
        Y=imul(inv(bar(ga)),X)
        trs.append((tr(Y),tr(imul(Y,((1,0),(0,-1))))))
    C[min(trs,key=lambda t:abs(t[0]))]+=1
    n+=1
    if n<15: print(s,x,y,trs)
print(C.most_common(15))
