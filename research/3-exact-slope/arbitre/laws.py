import sys
from sympy import isprime, primerange
def load(fn):
    return set(int(l.split()[0]) for l in open(fn))
for fn,LIM in [('mine12000.txt',12000),('research/2-composite-denominators/eq12000.txt',12000),('mine12000.txt',6000)]:
    C=load(fn); C={s for s in C if s<LIM}
    print('==',fn,'s <',LIM)
    def law(p,pred,name):
        bad=[];n=0;pos=0
        for q in primerange(2,LIM//p+1):
            s=p*q
            if s>=LIM: break
            n+=1; has=s in C; pos+=has
            if has!=pred(q): bad.append((q,has))
        print(f'{name}: tested {n} primes q (s={p}q<{LIM}), with coincidence {pos}, exceptions {bad[:12]}{"..." if len(bad)>12 else ""} ({len(bad)})')
    law(3,lambda q:q%9 in(1,8),'3q, q=+-1 mod 9')
    law(5,lambda q:q%25 in(1,24),'5q, q=+-1 mod 25')
    law(4,lambda q:q%16 in(1,15) and q!=17,'4p, p=+-1 mod 16, p!=17')
    law(7,lambda q:q%7 in(1,6,2,5),'7q, q=+-1,+-2 mod 7')
