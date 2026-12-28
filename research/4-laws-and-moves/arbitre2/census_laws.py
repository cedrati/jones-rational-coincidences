import gzip
from sympy import isprime, primerange
groups=[list(map(int,l.split())) for l in gzip.open('/home/claude/jones/census/coincidences.txt.gz','rt')]
ps={g[0] for g in groups}
for L,cls,mod in ((3,None,9),(5,{1,24},25),(7,{1,2,5,6},7)):
    rs=[r for r in primerange(2,20000//L+1) if r!=L and L*r<20000]
    tw=[r for r in rs if L*r in ps]
    if L==3: print('3r: primes r',len(rs),'with twins:',tw); continue
    inc=[r for r in rs if r%mod in cls]; out=[r for r in rs if r%mod not in cls]
    print(f'{L}r: primes',len(rs),' in classes',len(inc),' twins among them',sum(r in tw for r in inc),
          ' exceptions (class but no twins):',[r for r in inc if r not in tw],
          ' twins outside classes:',[r for r in out if r in tw], ' #outside',len(out))
# also p=9, 25, 49 etc
print('prime powers 3^k in census:',[p for p in ps if p in (9,27,81,243,729,2187,6561)])
