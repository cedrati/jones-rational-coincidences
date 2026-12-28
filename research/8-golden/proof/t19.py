import pickle
from lib import *
reps=pickle.load(open('reps.pkl','rb'))
from collections import Counter
C=Counter(); k=0
for (s,x,y),(g,R) in sorted(reps.items()):
    lams=[]
    for a,b in R:
        M=rho(gam(a,s)); M2=rho(gam(b,s))
        top=add(M[0][0],mul(DEL,M[0][1]),-1)
        lam=add(top,sc(M2[0][0],1,-1),-1)
        lams.append((len(lam),norm(lam)))
    best=min(lams)
    if not g and k<25: print(s,x,y,best); k+=1
    C[(g,best[0]<=3)]+=1
print(C)
