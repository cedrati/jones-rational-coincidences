from math import gcd
from collections import Counter
def sqs(p): return {x*x%p for x in range(p) if gcd(x,p)==1}
C=Counter(); ex=[]
for line in open('/home/claude/note45/cases/c3000_pairs.txt'):
    t,s,a,b=line.split(); s,a,b=int(s),int(a),int(b)
    if t!='JJ': continue
    par='odd' if s%2 else 'even'
    S=sqs(s); A,B=a%s,b%s
    na=(B-A)*(A*B-1)%s==0
    osq=A*B%s in S; he=osq or (-A*B)%s in S
    hom=B in {A,(-A)%s,pow(A,-1,s),(-pow(A,-1,s))%s}
    C[(par,'noteA',na)]+=1; C[(par,'qr_sq',osq)]+=1; C[(par,'he',he)]+=1; C[(par,'homeo',hom)]+=1
    if par=='even' and not he and len(ex)<8: ex.append((s,a,b))
for k in sorted(C): print(k,C[k])
print('even, not h.e. examples:',ex)
