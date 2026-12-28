from sympy import factorint, totient, divisors, gcd, legendre_symbol
from fractions import Fraction
def genus_G0(N):
    f=factorint(N); mu=1
    for p,e in f.items(): mu*=p**e+p**(e-1)
    def kr(a,p): # Kronecker (a/p) for p prime
        if p==2: return 0 if a%2==0 else (1 if a%8 in (1,7) else -1)
        return legendre_symbol(a%p,p) if a%p else 0
    n2=0 if N%4==0 else 1
    if N%4: 
        for p in f: n2*=1+kr(-4,p)
    n3=0 if N%9==0 else 1
    if N%9:
        for p in f: n3*=1+kr(-3,p)
    ninf=sum(totient(gcd(d,N//d)) for d in divisors(N))
    g=1+Fraction(mu,12)-Fraction(n2,4)-Fraction(n3,3)-Fraction(ninf,2)
    return g,mu,n2,n3,ninf
for b in (3,5,7,11,13,17,19,23,29,31,41):
    print(b,genus_G0(b*b))
# sanity known: X0(11)=1, X0(37)=2, X0(49)=1, X0(25)=0, X0(121)=6
print([genus_G0(N)[0] for N in (11,37,49,25,121,169,23,389)])
