import pickle
from math import gcd
rest=pickle.load(open('rest.pkl','rb'))
def orbit(a,s):
    a%=s; i=pow(a,-1,s); return {a,s-a,i,s-i}
def isg(O,s): return any((y*y+y-1)%s==0 or (y*y-y-1)%s==0 for y in O)
c={'Sside_golden':0,'Jside_golden':0,'neither':0}
ex=[]
for s,oa,ob in rest:
    gs=isg(orbit(ob,s),s); gj=isg(orbit(oa,s),s)
    if gs: c['Sside_golden']+=1
    if gj: c['Jside_golden']+=1
    if not gs and not gj:
        c['neither']+=1
        if len(ex)<20: ex.append((s,oa,ob))
print(c); print(ex)
