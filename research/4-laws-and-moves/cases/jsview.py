def orb(a,s):
    a%=s; i=pow(a,-1,s); return min(a,s-a,i,s-i)
def rcf(a,s):
    out=[]
    while s: out.append(a//s); a,s=s,a%s
    return out
L=[l.split() for l in open('c3000_pairs.txt') if l.startswith('JS')]
from ql import *
for t,s,a,b in L[:45]:
    s,a,b=int(s),int(a),int(b)
    # choose reps a in orbit / b in orbit with exact equality J_a ~ Sigma_b
    best=None
    for x in {a,s-a,pow(a,-1,s),s-pow(a,-1,s)}:
        Jx=entries(x,s)[4]
        for y in {b,s-b,pow(b,-1,s),s-pow(b,-1,s)}:
            if norm(Jx)==norm(entries(y,s)[2]): best=(x,y); break
        if best: break
    x,y=best
    print(s,'J:',x,rcf(s,x),' S:',y,rcf(s,y), ' (x-y)%s=',(x-y)%s,' x*y%s=',x*y%s, 'gcd',__import__('math').gcd(s,(x-y)))
