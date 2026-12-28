from collections import defaultdict
from sympy import primerange, isprime
from census_keys import pairs
from classes import B1,B2
P=defaultdict(list)
for p,a,b in pairs(): P[p].append((a,b))
for l in [3,5,7,11,13,17,19,23,29,31]:
    rs=[r for r in primerange(l+1,20000//l+1) if l*r<20000]
    yes={r for r in rs if l*r in P}
    print(f"\n== l={l}: {len(rs)} primes r, {len(yes)} with twins; blocked-having r:",
          [r for r in rs if any((l*r,a,b) in B1|B2 for a,b in P.get(l*r,[]))][:12])
    for m in [l, l*l, 2*l*l if l>2 else 8]:
        cls=defaultdict(lambda:[0,0])
        for r in rs: cls[r%m][r in yes]+=1
        pure=sum(1 for c in cls.values() if c[0]==0 or c[1]==0)
        print(f" mod {m}: {pure}/{len(cls)} pure classes")
        if m==l*l:
            ally=sorted(k for k,c in cls.items() if c[0]==0); alln=sorted(k for k,c in cls.items() if c[1]==0)
            mixed={k:tuple(c) for k,c in cls.items() if c[0] and c[1]}
            print("  always twins:",ally[:40]); print("  never:",len(alln),"mixed:",dict(sorted(mixed.items())))
    if l<=7:
        print("  r without twins:",[r for r in rs if r not in yes][:40])
