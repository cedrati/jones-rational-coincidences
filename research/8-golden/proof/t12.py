import pickle
from lib import *
reps=pickle.load(open('reps.pkl','rb'))
def cf(p,q):
    o=[]
    while q: o.append(p//q); p,q=q,p%q
    return o
out=[]
for (s,x,y),(g,R) in sorted(reps.items()):
    if g: continue
    best=min(R,key=lambda ab:(len(cf(ab[0],s))+len(cf(ab[1],s)),ab))
    a,b=best
    out.append((s,a,b,cf(s,a),cf(s,b)))
for o in out[:70]: print(*o)
