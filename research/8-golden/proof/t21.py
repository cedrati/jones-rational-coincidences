from lib import *
import random
random.seed(1)
def bar(A): (a,b),(c,d)=A; return ((a,-b),(-c,d))
def inv(A): (a,b),(c,d)=A; return ((d,-b),(-c,a))
U=((0,-1),(1,1))
ok=0
for it in range(300):
    g=((1,0),(0,1))
    for _ in range(random.randint(1,12)):
        g=imul(g,random.choice([((1,1),(0,1)),((1,-1),(0,1)),((0,-1),(1,0))]))
    gm=imul(imul(g,U),inv(bar(g)))
    (a,b),(c,d)=gm; assert d-a==1
    if c==0: continue
    M=rho(gm); W=rho(imul(gm,bar(gm)))
    v=[add(M[i][0],mul(DEL,M[i][1]),-1) for i in range(2)]
    rhs=[add(ONE if i==0 else {}, W[i][0],-1) for i in range(2)]
    assert v==rhs,(g,gm)
    ok+=1
print('vector identity on random twisted conjugates:',ok,'ok')
