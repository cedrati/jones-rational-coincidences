from mylib import *
import random
# 1. S fast == S naive for all a, s<120
bad=0;n=0
for s in range(2,120):
    for a in range(1,s):
        if gcd(a,s)!=1: continue
        n+=1
        if S(a,s)!=S_naive(a,s): bad+=1
print('S fast vs naive: fractions',n,'mismatch',bad)
print('S(2/7)=',S_naive(2,7), ' S(3/7)=',S_naive(3,7))
# README check: 2S'(1) = N s + a* - a
bad=0
for s in range(2,300):
    for a in range(1,s):
        if gcd(a,s)!=1: continue
        P=S(a,s); N=P.degree(); c=[int(x) for x in P.coeffs()]
        d1=sum(i*x for i,x in enumerate(c)); ai=pow(a,-1,s)
        if 2*d1!=N*s+ai-a or c[-1]!=1 or sum(c)!=s: bad+=1
print('Theorem 5 check s<300 failures:',bad)
# 2. Jones note A vs Kauffman bracket
known={(3,1):'trefoil',(5,2):'figure8'}
print('J(3/1)=',Jnorm(3,1),' J(5/2)=',Jnorm(5,2),' J(5/1)=',Jnorm(5,1), 'J(7/2)', Jnorm(7,2))
same=mir=0;tot=0
for p in range(3,400,2):
    for q in range(1,p):
        if gcd(p,q)!=1: continue
        tot+=1
        jb=bracket_to_u(bracket_knot(p,q)); ja=Jnorm(p,q)
        if ja==jb: same+=1
        elif ja==mirror(jb): mir+=1
print('noteA vs bracket: total',tot,'equal',same,'equal to mirror',mir)
