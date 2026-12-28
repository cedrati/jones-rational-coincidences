import sympy as sp
from math import gcd
exec(open('conj12.py').read().split("# the published")[0])
u=sp.symbols('u');inv=lambda f:sp.expand(sp.together(f.subs(u,1/u)))
Ss=sp.Matrix([[0,-1],[1,0]]);Tt=sp.Matrix([[u,1],[0,1/u]]);de=u-1/u;N=de**2+1
def rep(x):
    a,b,c,d=x;w=[]
    while c:k=a//c;w.append(k);a,b=a-k*c,b-k*d;a,b,c,d=c,d,-a,-b
    M=sp.eye(2)
    for k in w:M=(M*Tt**k*Ss).applyfunc(sp.expand)
    M=(M*Tt**(a*b)).applyfunc(sp.expand);return M.applyfunc(sp.expand)*a
theta=lambda f:sp.expand(u*sp.diff(sp.expand(f),u))
ok=0;n=0
for p in list(range(3,24))+[24,25,31,51]:
    for a in range(1,p):
        if gcd(a,p)>1:continue
        d=pow(a,-1,p);x=(a,(a*d-1)//p,p,d);M=rep(x);s10=M[1,0]
        # 1. S_{a/p}(u^2) = +- u^k s10
        S=sum(c*u**(2*i) for i,c in enumerate(RS(a+p,p)[1]));r=sp.cancel(sp.expand(s10)/S);e1=sp.simplify(r**2-u**(2*sp.degree(sp.numer(sp.together(r)),u)-2*sp.degree(sp.denom(sp.together(r)),u)))==0
        # 2. J = tr(x T) - u tr x ; J(1)=p ; -theta J(1) = tr x ; J J' = N s10 s10' - delta^2
        J=sp.expand((M*Tt).trace()-u*M.trace());e2=J.subs(u,1)==p;e3=-theta(J).subs(u,1)==a+d
        e4=sp.expand(J*inv(J)-(N*s10*inv(s10)-de**2))==0
        # 3. theta^2 (J J')(1) = 2 p M2 - 2 tr^2 , M2 = theta^2 J (1) integer
        M2=theta(theta(J)).subs(u,1);e5=theta(theta(J*inv(J))).subs(u,1)==2*p*M2-2*(a+d)**2 and M2==int(M2)
        n+=1;ok+=all((e1,e2,e3,e4,e5))
        if not all((e1,e2,e3,e4,e5)):print(p,a,e1,e2,e3,e4,e5)
print(n,'fractions checked, all five identities exact for',ok)
# the published propositions used at the end, for primes < 200
bad=0
for p in [k for k in range(3,200) if all(k%j for j in range(2,int(k**.5)+1))]:
    Sx={a:RS(a+p,p)[1] for a in range(1,p)}
    for a in range(1,p):
        rv=lambda c:c[::-1]
        if Sx[p-a]!=rv(Sx[a]) or Sx[pow(a,-1,p)]!=rv(Sx[a]) or ((Sx[a]==rv(Sx[a]))!=(a*a%p==1)):bad+=1
print('Prop 3.2, 3.4, Thm 3.6 for primes < 200: failures',bad)
