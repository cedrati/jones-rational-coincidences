from rho import *
from sympy import factorint
def info(a,s):
    p=Spoly(a,s);N=len(p)-1
    return p,N,[sum(cf*(2*j-N)**k for j,cf in enumerate(p)) for k in range(6)]
def s2f(a,s):
    ai=inv(a,s); return 60*s*s*s22(a,s)+F((a-ai)**2+2,s)+F(5*s*s-11*s,3)
for s,a,b in [(656,169,87),(660,211,101),(3196,1251,1115),(3960,899,701),(4687,741,632),(4819,1937,1632),(8052,2275,1813),(9538,2125,1137),(9669,3371,2785),(10087,2341,1626),(11661,5440,1484),(303,224,22)]:
    pa,Na,sa=info(a,s); pb,Nb,sb=info(b,s)
    k=next((i for i in range(6) if sa[i]!=sb[i]),None)
    print(s,factorint(s),a,b,'N',Na,Nb,'sigma differ first at k=',k, sa[k] if k is not None else '', sb[k] if k is not None else '',
          'S equal?',pa==pb,'s22 eq?',s22(a,s)==s22(b,s),'s2formula ok',s2f(a,s)==sa[2] and s2f(b,s)==sb[2],
          'gcd(a-b,s)',gcd(a-b,s),'gcd(ab+1,s)',gcd(a*b+1,s),'ded eq?',ded(a,s)==ded(b,s))
