import pickle
from collections import defaultdict
reps=pickle.load(open('reps.pkl','rb'))
def orb(a,s):
    i=pow(a,-1,s); return min({a%s,(-a)%s,i,(-i)%s})
par={}
def f(x):
    while par.setdefault(x,x)!=x: x=par[x]
    return x
def un(x,y): par[f(x)]=f(y)
for l in open('/home/claude/note44_pente/staging/research/4-laws-and-moves/cases/c3000_pairs.txt'):
    t,s,x,y=l.split()[:4]; s,x,y=int(s),int(x),int(y)
    if t=='JS': un((s,'J',orb(x,s)),(s,'S',orb(y,s)))
    elif t=='SS': un((s,'S',orb(x,s)),(s,'S',orb(y,s)))
    elif t=='JJ': un((s,'J',orb(x,s)),(s,'J',orb(y,s)))
goldcls=set()
for (s,x,y),(g,R) in reps.items():
    if g: goldcls.add(f((s,'J',orb(x,s))))
comp=0; nogr=0; rest=[]
def golden_roots(s): return [a for a in range(1,s) if (a*a+a-1)%s==0]
for (s,x,y),(g,R) in sorted(reps.items()):
    if g: continue
    if f((s,'J',orb(x,s))) in goldcls: comp+=1; continue
    if not golden_roots(s): nogr+=1
    rest.append((s,x,y))
print('nongolden in a class with golden pair:',comp,' rest',len(rest),' of which s without golden root:',nogr)
pickle.dump(rest,open('rest.pkl','wb'))
