from f4 import test
from collections import Counter
C=Counter()
for q in range(2,12):
    r=test([q,q+1,1,q,q-1,q+2],[q,q+3,q-1,q,q+2]); C[('F5', r if isinstance(r,str) else 'ok')]+=1
print(C); C=Counter()
for q in range(2,9):
  for k in range(3,12):
    r=test([q,k,1,q,k-2,q+2],[q,k+2,k-2,q,q+2]); C[('F5k',k==q+1, r if isinstance(r,str) else 'ok')]+=1
print(C)
