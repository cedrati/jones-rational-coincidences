from mylib import S, S_naive, gcd
def classes(s):
    D={}
    for a in range(1,s):
        if gcd(a,s)==1: D.setdefault(tuple(int(c) for c in S_naive(a,s).coeffs()),[]).append(a)
    out=[]
    for k,v in D.items():
        # nontrivial if two members not related by a=b or ab=-1
        for i in range(len(v)):
            for j in range(i+1,len(v)):
                a,b=v[i],v[j]
                if (a-b)%s and (a*b+1)%s: out.append((a,b))
    return out
for s in (8,14,22,35,55,68):
    print(s,'nontrivial coincidences:',classes(s))
for s,a,b in ((91,19,32),(133,29,36),(143,53,64),(187,32,43)):
    print(s,(a,b),'S equal:',S_naive(a,s)==S_naive(b,s),' nontrivial:',(a-b)%s!=0 and (a*b+1)%s!=0)
# s=68: (N, a*-a) candidate pairs among reps
s=68; reps=[a for a in range(1,s) if gcd(a,s)==1 and a<= (-pow(a,-1,s))%s]
key=lambda a:(S(a,s).degree(), pow(a,-1,s)-a)
from collections import Counter
c=Counter(key(a) for a in reps); print('s=68 reps',len(reps),'groups of size>=2 under (N,a*-a):',[k for k,v in c.items() if v>1])
