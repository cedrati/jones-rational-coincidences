from lib import *
cls=[list(map(int,l.split())) for l in open('../eq12000.txt')]
for c in cls[:30]:
    s=c[0]
    print(s, end=': ')
    for a in c[1:]:
        b=(-inv(a,s))%s
        print(a, digits(a,s), '|', b, digits(b,s), end='   ;   ')
    print()
    P=[Spoly(a,s) for a in c[1:]]; assert all(p==P[0] for p in P)
