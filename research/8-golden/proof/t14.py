from lib import *
import pickle
reps=pickle.load(open('reps.pkl','rb'))
nb=0
for (s,x,y),(g,R) in reps.items():
    if not g and any((b-a+1)%s==0 for a,b in R): nb+=1
print('nongolden pairs having a rep with b=a-1:',nb)
# converse: J_a = u^{-1} Sigma_{a-1} (or ~) only for golden ?
cnt={'gold':0,'nongold_eq':0,'nongold_vec':0}
ex=[]
for s in range(3,700):
    for a in range(2,s):
        if gcd(a,s)!=1 or gcd(a-1,s)!=1: continue
        Ja=Jon(a,s); Sb=Sig(a-1,s)
        if unit(Ja,Sb) or unit(Ja,prime(Sb)):
            if (a*a+a-1)%s==0: cnt['gold']+=1
            else: cnt['nongold_eq']+=1; ex.append((s,a,unit(Ja,Sb),unit(Ja,prime(Sb))))
print(cnt, ex[:10])
