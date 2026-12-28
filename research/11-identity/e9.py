from lam import *
def cfval(c):
    p,q=1,0
    for x in reversed(c): p,q=x*p+q,p
    return p,q
for p in (3,4,5):
  for k in (1,2,3):
    s,a,b=F3(p,k)
    P,Q=cfval([k,p,k+p,1,p-1])
    ai=pow(a,-1,s); bi=pow(b,-1,s)
    print(p,k,s,a,b,'rem',P,Q, 'Q mod s in', [nm for nm,v in [('a',a),('-a',-a),('a*',ai),('-a*',-ai),('b',b),('-b',-b),('b*',bi),('-b*',-bi)] if (Q-v)%s==0] if P==s else '-')
