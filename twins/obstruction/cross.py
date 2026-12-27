"""150 random cases of results.txt, computed again by homcheck_first.py (linear elimination modulo a prime, another program)."""
import random,homcheck_first as H
from fractions import Fraction as F
random.seed(3);L=open('results.txt').read().splitlines();random.shuffle(L);n=ok=0;kind=[0,0]
for l in L:
    a,b=l.split('|');p,q1,q2=map(int,a.split());q1%=p;q2%=p
    for x in b.split():
        bb,r=x[2:].split(',');i,v=r.split(':');bb=int(bb);i=int(i)
        if not 100<i<1600 or n>=150 or kind[v=='DIFF']>=75:continue
        for q in (q2,pow(q2,-1,p)):
            t=F(q-q1,p)
            if t.denominator==bb:break
        else:raise SystemExit('orientation')
        s=pow(q1,-1,p);h=H.test(t,(q1,(q1*s-1)//p,p,s));n+=1;kind[v=='DIFF']+=1;ok+=h[0]==i and h[3]==(v=='DIFF')
print(n,'cases (',kind[0],'same,',kind[1],'different ), agreement:',ok)
if not (n==150 and ok==150 and kind==[75,75]):raise SystemExit('ERROR: expected 150 cases and 150 agreements')
