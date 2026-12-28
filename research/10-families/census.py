import sys,pickle; sys.path.insert(0,'/home/claude/note50_doree')
from lib import *
reps=pickle.load(open('/home/claude/note50_doree/reps.pkl','rb'))
from collections import Counter
def Jtor(m): # (u^m - N6 u^-m)/delta  = J(S T^-m S^-1)
    M=rho(((1,0),(m,1))) if m!=0 else ID
    return add(M[1][0],mul(DEL,M[1][1]),-1)
TOR={}
for m in range(-60,61):
    t=Jtor(m); TOR.setdefault(norm(t),m); TOR.setdefault(norm(prime(t)),('mir',m))
C=Counter(); ex=[]
for (s,x,y),(g,R) in sorted(reps.items()):
    found=None
    for a,b in R:
        M=rho(gam(a,s)); M2=rho(gam(b,s))
        top=add(M[0][0],mul(DEL,M[0][1]),-1)
        lam=add(top,sc(M2[0][0],1,-1),-1)
        if norm(lam) in TOR: found=TOR[norm(lam)]; break
    C[(g,found is not None)]+=1
    if found is None and len(ex)<10 and not g: ex.append((s,x,y))
print(C); print('ex non torique',ex)
