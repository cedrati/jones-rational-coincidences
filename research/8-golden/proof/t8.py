import pickle
from collections import Counter
reps=pickle.load(open('reps.pkl','rb'))
def quad(a,s,B=6):
    out=[]
    for al in range(1,B+1):
        for be in range(-B,B+1):
            for ga in range(-B,B+1):
                if (al*a*a+be*a+ga)%s==0: out.append((al,be,ga))
    return out
C=Counter()
for (s,x,y),(g,R) in sorted(reps.items()):
    if g: continue
    for a,b in R:
        d=(b-a)%s; d= d if d<s/2 else d-s
        if abs(d)==3:
            ast=pow(a,-1,s)
            print(s,a,b,'a*-a',ast-a,quad(a,s)[:3]); break
