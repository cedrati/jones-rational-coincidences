from ql import *
from math import gcd
def orbit(a,s):
    a%=s; i=pow(a,-1,s); return min(a,s-a,i,s-i)
JS=[tuple(map(int,l.split()[1:])) for l in open('c3000_pairs.txt') if l.startswith('JS')]
JSset={(s,orbit(a,s),orbit(b,s)) for s,a,b in JS}
gold=set(); n=0
for s in range(5,3000):
    for a in range(2,s):
        if (a*a+a-1)%s==0 and gcd(a-1,s)==1:
            gold.add((s,orbit(a,s),orbit(a-1,s)))
print('golden orbit-pairs s<3000:',len(gold),' in JS census:',len(gold&JSset),' JS not golden:',len(JSset-gold))
rest=sorted(JSset-gold)
print('first non-golden JS:',rest[:25])
import pickle; pickle.dump(rest,open('rest.pkl','wb'))
