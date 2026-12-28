from lib import *
from collections import Counter
cls=[list(map(int,l.split())) for l in open('../eq12000.txt')]
def word(cf): return ''.join(('L' if i%2==0 else 'R')*a for i,a in enumerate(cf))
def canon_cyc(w):
    return min(w[i:]+w[:i] for i in range(len(w)))
def variants(w):
    sw=w.translate(str.maketrans('LR','RL'))
    return {'id':canon_cyc(w),'rev':canon_cyc(w[::-1]),'swap':canon_cyc(sw),'swaprev':canon_cyc(sw[::-1])}
import sys
N=int(sys.argv[1])
stat=Counter(); ex=[]
for c in cls[:N]:
    s=c[0]
    for i in range(1,len(c)):
        for j in range(i+1,len(c)):
            a,b=c[i],c[j]
            hit=set()
            for x in (a,(-inv(a,s))%s):
                for y in (b,(-inv(b,s))%s):
                    wx=word(rcf(x,s)); vy=variants(word(rcf(y,s)))
                    cx=canon_cyc(wx)
                    for k,v in vy.items():
                        if v==cx: hit.add(k)
            stat[tuple(sorted(hit))]+=1
            if not hit and len(ex)<10: ex.append((s,a,b))
print(stat); print(ex)
