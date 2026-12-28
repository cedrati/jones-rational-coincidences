# Exact verification of the closed formulas for S(1), S'(1), S''(1), sigma1, sigma2, sigma3
from rho import *
from sig2formula import sigma2_formula
import random
random.seed(2026)
def s31(h,k): return s13(inv(h,k),k)
n=0;bad=[0]*7
cases=[(a,s) for s in range(2,150) for a in range(1,s) if gcd(a,s)==1]
cases+= [(a,s) for s in random.sample(range(150,700),40) for a in random.sample(range(1,s),12) if gcd(a,s)==1]
for a,s in cases:
    p=Spoly(a,s); N=len(p)-1; ai=inv(a,s); t=ai-a
    sig=[sum(cf*(2*j-N)**k for j,cf in enumerate(p)) for k in range(4)]
    d=ders(p,3)
    S22=s22(a,s)
    s2=60*s*s*S22+F(t*t+2,s)+F(5*s*s-11*s,3)
    s3=240*s*(s13(a,s)-s31(a,s))+180*t*s*S22+F(t**3,s*s)+t*(5*s-11+F(6,s*s))
    checks=[d[0]==s, p[0]==1 and p[-1]==1, sig[1]==t, 2*d[1]==N*s+t, sig[2]==s2, sig[3]==s3,
            F(d[2])==(s2+2*N*t+N*N*s)/4-F(N*s+t,2)]
    n+=1
    for i,c in enumerate(checks):
        if not c: bad[i]+=1
    if s<90 and sigma2_formula(a,s)!=sig[2]: bad[4]+=1000
print(n,'fractions; failures [S(1),monic&S(0)=1,sigma1,S\'(1),sigma2,sigma3,S\'\'(1)] =',bad)
