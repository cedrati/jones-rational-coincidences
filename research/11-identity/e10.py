from e7 import *
import sys
B=10
small=[((a,b),(c,d)) for a,b,c,d in product(range(-B,B+1),repeat=4) if a*d-b*c==1]
def best(s,a,b,nm):
    ga=gam(a,s); gb=gam(b,s); G=ops[nm](ga); res=[]
    for X in small:
        Y=M(inv(M(X,G)),gb)
        if mx(Y)<=12: res.append((mx(X)+mx(Y),X,Y))
    res.sort(); return res[:3]
for n in (3,4,5,6,7):
    print('F1',n,F1(n),best(*F1(n),'id'))
for n in (4,5,6,7,8):
    print('F2',n,F2(n),best(*F2(n),'inv'))
