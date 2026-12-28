from rho import *
def f10(A,C,D):  # conjectured/derived lower-left of cocycle d for gamma=(A,*;C,D), C>0
    return F(2*D**3-5*D*C*C,3*C)+F(2*A,C)+80*C*C*s13(D,C)
def sigma2_formula(x,c):
    y=inv(x,c); b=(x*y-1)//c
    r=f10(x,c,y); dm=f10(-y,c,-x); qq=-f10(-c,x,b)
    return -2*c-2*b+F(x)*r/2-dm/(2*x)+F(c*c)*qq/(2*x)
if __name__=='__main__':
    bad=0;n=0
    for s in range(2,90):
        for a in range(1,s):
            if gcd(a,s)==1:
                p=Spoly(a,s);N=len(p)-1
                sig2=sum(cf*(2*j-N)**2 for j,cf in enumerate(p))
                n+=1
                if sigma2_formula(a,s)!=sig2: bad+=1
    print(n,'fractions, mismatches',bad)
