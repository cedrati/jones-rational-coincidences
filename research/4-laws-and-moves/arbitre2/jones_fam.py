from mylib import *
def pq(A):  # [a1;a2..an] -> (p,q)
    p0,p1=1,A[0]; q0,q1=0,1
    for a in A[1:]: p0,p1=p1,a*p1+p0; q0,q1=q1,a*q1+q0
    return p1,q1
F1=lambda m:[2,1,3,2,m,1,1,2]; G1=lambda m:[2,2,m,1,1,1,3,2]
F2=lambda m:[2,1,3,1,1,m,2,2]; G2=lambda m:[2,1,1,m,2,1,3,2]
for name,F,G,form in (('F1~G1',F1,G1,lambda m:5*(25*m+26)),('F2~G2',F2,G2,lambda m:5*(25*m+24))):
    ok=[];info=[]
    for m in range(1,21):
        p,q=pq(F(m)); p2,q2=pq(G(m)); assert p==p2==form(m),(p,p2,form(m))
        ja,jb=Jnorm(p,q),Jnorm(p,q2)
        jb2=bracket_to_u(bracket_knot(p,q)), bracket_to_u(bracket_knot(p,q2))
        eq= ja==jb and jb2[0]==jb2[1]
        nontriv= (q-q2)%p!=0 and (q*q2-1)%p!=0
        ok.append(eq and nontriv)
        if m<=3: info.append((m,p,q,q2,eq,nontriv))
    print(name,'m=1..20 all equal & nontrivial:',all(ok),info)
# nontriviality for all m: p=alpha m+beta, q,q2 linear in m -> alpha^2(q q2 -1) mod p is constant K(m)? compute generically with sympy
import sympy as sp
m=sp.symbols('m')
def lin(F):
    p1,q1=pq(F(1)); p2,q2=pq(F(2)); return (p2-p1)*m+(2*p1-p2),(q2-q1)*m+(2*q1-q2)
for name,F,G in (('F1',F1,G1),('F2',F2,G2)):
    P,Q=lin(F); P2,Q2=lin(G); assert sp.expand(P-P2)==0
    for mm in (5,9,13): assert (P.subs(m,mm),Q.subs(m,mm))==pq(F(mm)) and Q2.subs(m,mm)==pq(G(mm))[1]
    expr=sp.expand(Q*Q2-1); al=sp.Poly(P,m).LC(); be=P.subs(m,0)
    # substitute m = (P - be)/al : al^2 (Q Q2 -1) = poly in P ; remainder mod P is value at P=0, i.e. m=-be/al
    K=sp.simplify(al**2*expr.subs(m,sp.Rational(-be,al)))
    print(name,'p=',P,' q=',Q,' q\'=',Q2,'  al^2(qq\'-1) == ',K,' mod p ; so p | qq\'-1 needs p | K')
print('--- exact unit (same eps,j for all m) ---')
def exact(p,q):
    c,lo=J_noteA(p,q)
    while c and c[0]==0: c.pop(0); lo+=1
    return c,lo
for name,F,G in (('F1',F1,G1),('F2',F2,G2)):
    units=set()
    for mm in range(1,21):
        p,q=pq(F(mm)); _,q2=pq(G(mm))
        (c1,l1),(c2,l2)=exact(p,q),exact(p,q2)
        eps= 1 if c1==c2 else (-1 if c1==[-x for x in c2] else None)
        units.add((eps,l1-l2))
    print(name,'units over m=1..20:',units)
