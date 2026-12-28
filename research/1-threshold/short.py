exec(open('conj12.py').read().split("# the published")[0])
from math import gcd
n=bad=0
for p in range(2,400):
    for a in range(1,p):
        if gcd(a,p)>1:continue
        S=RS(a+p,p)[1];d1=sum(i*c for i,c in enumerate(S));n+=1
        bad+=(2*d1-(pow(a,-1,p)-a))%p!=0 or sum(S)!=p
print(n,'fractions; failures of 2S\'(1)=1/a-a mod p:',bad)
