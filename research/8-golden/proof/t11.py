import pickle
from lib import *
from collections import Counter
reps=pickle.load(open('reps.pkl','rb'))
C=Counter()
for (s,x,y),(g,R) in sorted(reps.items()):
    if g: continue
    roots=golden_roots(s)
    if not roots: C['no golden root']+=1; continue
    found=None
    for a,b in R:
        for r in roots:
            for al in range(-4,5):
                for be in range(-6,7):
                    if (a-(al*r+be))%s==0:
                        for al2 in range(-4,5):
                            for be2 in range(-6,7):
                                if (b-(al2*r+be2))%s==0:
                                    cand=(abs(al)+abs(be)+abs(al2)+abs(be2),(al,be,al2,be2))
                                    if found is None or cand<found: found=cand
    C[found[1] if found else None]+=1
print(C.most_common(25))
