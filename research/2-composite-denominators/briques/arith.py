import sys
from sympy import factorint, isprime
from collections import Counter, defaultdict
cls=[list(map(int,l.split())) for l in open('../eq12000.txt')]
S=Counter(c[0] for c in cls)
def typ(s):
    f=factorint(s); return tuple(sorted(f.values(),reverse=True)), f
# which s have coincidences
ss=sorted(S)
print("nb s with coincidences",len(ss), "first 60:",ss[:60])
print("primes among them:",[s for s in ss if isprime(s)])
pp=[s for s in ss if len(factorint(s))==1]; print("prime powers:",pp[:40], len(pp))
# for each prime power, which l
print(Counter(list(factorint(s))[0]%4 for s in pp))
# smallest per type
bytype=defaultdict(list)
for s in ss:
    f=factorint(s); key=tuple(sorted(f.values(),reverse=True)); bytype[key].append(s)
for k in sorted(bytype,key=lambda k:(len(k),k)): print(k, len(bytype[k]), bytype[k][:12])
# density: fraction of s of each type that have coincidences
tot=defaultdict(int)
for s in range(2,12000):
    f=factorint(s); tot[tuple(sorted(f.values(),reverse=True))]+=1
for k in sorted(bytype,key=lambda k:(len(k),k)): print("type",k,"have",len(bytype[k]),"of",tot[k])
