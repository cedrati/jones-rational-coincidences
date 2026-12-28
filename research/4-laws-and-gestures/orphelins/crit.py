# test arithmetic criteria for l^2 having coincidences (l<12000, l=1 mod 4)
import sympy, math, collections
D={}
for f in ('pp2.txt','pp2b.txt'):
    for l in open(f):
        t=l.split(); D[int(t[0])]=int(t[3])>0
Y=[l for l in D if D[l]]; N=[l for l in D if not D[l]]
print('yes',len(Y),'no',len(N))
def sq2(p):
    for x in range(1,math.isqrt(p)+1):
        y2=p-x*x; y=math.isqrt(y2)
        if y*y==y2 and x%2==1: return x,y   # x odd, y even
def sqrtm1(p):
    for g in range(2,p):
        r=pow(g,(p-1)//4,p)
        if r*r%p==p-1: return min(r,p-r)
def fibentry(p):
    a,b,k=0,1,0
    while True:
        a,b=b,(a+b)%p; k+=1
        if a==0: return k
props={
 'l mod 8': lambda p:p%8,
 'l mod 3': lambda p:p%3,
 'l mod 5': lambda p:p%5,
 'l mod 12': lambda p:p%12,
 'l mod 16': lambda p:p%16,
 '2 quartique': lambda p: pow(2,(p-1)//4,p)==1,
 '3 RQ': lambda p: pow(3,(p-1)//2,p)==1,
 '5 RQ': lambda p: pow(5,(p-1)//2,p)==1,
 '13 RQ': lambda p: pow(13,(p-1)//2,p)==1,
 'y mod 8 (l=x^2+y^2,x impair)': lambda p: sq2(p)[1]%8,
 'x mod 4': lambda p: sq2(p)[0]%4,
 'x mod 3': lambda p: sq2(p)[0]%3,
 'y mod 3': lambda p: sq2(p)[1]%3,
 'h(-4l) mod 8': lambda p: sympy.ntheory.residue_ntheory and None,
 'ord_l(2) parite (l-1)/ord': lambda p: ((p-1)//sympy.n_order(2,p))%4,
 'entree Fibonacci (l-1)/z ou (l+1)/z mod 4': lambda p: ( (p-1)//fibentry(p) if (p-1)%fibentry(p)==0 else -((p+1)//fibentry(p)) )%4 if True else 0,
 'i=sqrt(-1) mod l, i mod 4': lambda p: sqrtm1(p)%4,
 'i < l/4': lambda p: sqrtm1(p)<p/4,
 'i^2+1 / l mod 4': lambda p: ((sqrtm1(p)**2+1)//p)%4,
}
for name,f in props.items():
    try:
        cy=collections.Counter(f(p) for p in Y); cn=collections.Counter(f(p) for p in N)
    except Exception as e: continue
    if None in cy: continue
    print(f"{name:45s} oui {dict(sorted(cy.items()))}  non {dict(sorted(cn.items()))}")
