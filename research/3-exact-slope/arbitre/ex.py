import random, sympy as sp
from fams import S_of, frac, S_cf
from math import gcd
def inv(a,s): return pow(a,-1,s)
def sig(S,k):
    N=len(S)-1; return sum(c*(2*j-N)**k for j,c in enumerate(S))
for s,a,b in [(72,47,11),(77,8,15),(8,1,3)]:
    Sa,Sb=S_of(a,s),S_of(b,s)
    print(s,a,b,"allowed",((a-b)*(a*b+1))%s==0,"N",len(Sa)-1,len(Sb)-1,"sig1",sig(Sa,1),sig(Sb,1),"a*-a",inv(a,s)-a,inv(b,s)-b,"sig2",sig(Sa,2),sig(Sb,2),"S equal",Sa==Sb)
# smallest s with pair (reps) same N, same a*-a, different sigma2
found=None
for s in range(2,200):
    K=[a for a in range(1,s) if gcd(a,s)==1 and a<=(s-inv(a,s))%s]
    D={}
    for a in K:
        S=S_of(a,s); D.setdefault((len(S)-1,inv(a,s)-a),[]).append((a,sig(S,2),S))
    for key,L in D.items():
        for i in range(len(L)):
            for j in range(i):
                if L[i][1]!=L[j][1] and found is None: found=(s,L[j][0],L[i][0],key)
    if found: break
print("smallest pair passing (i),(ii) but sigma2 differ:",found)
# sign of b-a in Theorem B
for p,m in [(3,1),(5,4)]:
    x=frac([p+1,p-2,1,m,p]);y=frac([p-1,1,m,p+1,p-1]); print("B-:",p,m,x.denominator,x.numerator,y.numerator,y.numerator-x.numerator)
    x=frac([p+1,p-1,m,1,p-1]);y=frac([p,m,1,p,p-1]); print("B+:",p,m,x.denominator,x.numerator,y.numerator,y.numerator-x.numerator)
# slot formula: generic symbolic + random concrete
q,K=sp.symbols('q K'); x=sp.Matrix(2,2,sp.symbols('x0:4')); y=sp.Matrix(2,2,sp.symbols('y0:4'))
Tk=sp.Matrix([[K,(K-1)/(q-1)],[0,1]])
lhs=(q-1)*(x*Tk*y)[1,0]; SX,DX,RY,SY=x[1,0],x[1,1],y[0,0],y[1,0]
rhs=K*SX*(SY+(q-1)*RY)-(SX+(1-q)*DX)*SY
print("slot formula generic symbolic difference:",sp.simplify(lhs-rhs))
Tq=sp.Matrix([[q,1],[0,1]]); Sq=sp.Matrix([[0,-1/q],[1,0]])
random.seed(7); ok=0
for it in range(300):
    def word(): 
        M=sp.eye(2)
        for _ in range(random.randint(1,6)): M=M*(Tq**random.randint(0,4) if random.random()<.6 else Sq)
        return M
    X,Y=word(),word(); k=random.randint(0,7)
    l=(q-1)*(X*Tq**k*Y)[1,0]; r=q**k*X[1,0]*(Y[1,0]+(q-1)*Y[0,0])-(X[1,0]+(1-q)*X[1,1])*Y[1,0]
    ok+= sp.cancel(l-r)==0
    # check Tq^k closed form
print("slot formula random words:",ok,"/300")
print("Tq^k closed form check k=0..8:",all(sp.simplify(Tq**k-sp.Matrix([[q**k,sum(q**i for i in range(k))],[0,1]]))==sp.zeros(2) for k in range(9)))
