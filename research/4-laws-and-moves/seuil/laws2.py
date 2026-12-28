from collections import defaultdict
from sympy import primerange
from census_keys import pairs
from classes import B1,B2
import sys
P=defaultdict(list)
for p,a,b in pairs(): P[p].append((a,b))
for l in map(int,sys.argv[1:]):
    rs=[r for r in primerange(l+1,20000//l+1)]
    print(f"== l={l}")
    for c in range(1,(l+1)//2):
        cl=[r for r in rs if r%l in (c,l-c)]
        y=[r for r in cl if l*r in P]; n=[r for r in cl if l*r not in P]
        print(f"  r=+-{c} mod {l}: {len(y)} yes / {len(n)} no ; no={n[:15]}{'...' if len(n)>15 else ''} ; yes={y[:8]}")
