from lib import *
# vector identity: rho(g_a) w_- = e1 + u^{-1} rho(g_{a-1}) e1
bad=0;n=0
for s in range(2,1500):
    for a in golden_roots(s):
        M=rho(gam(a,s)); M2=rho(gam(a-1,s))
        top=add(M[0][0],mul(DEL,M[0][1]),-1); bot=add(M[1][0],mul(DEL,M[1][1]),-1)
        ok = top==add(ONE,sc(M2[0][0],1,-1)) and bot==sc(M2[1][0],1,-1)
        n+=1; bad+= not ok
print('vector identity',n,'bad',bad)
