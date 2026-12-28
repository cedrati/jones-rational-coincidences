from lib import *
import random,time
random.seed(7); t=time.time(); n=0
# s = t^2+tr-r^2 primitive representation, a = qt+qr-pr
while n<40:
    r=random.randint(1,800); tt=random.randint(r,2000)
    if gcd(r,tt)!=1: continue
    s=tt*tt+tt*r-r*r
    a=next(x for x in range(1,s) if (x*x+x-1)%s==0) if s<2000 else None
    # find a via pt-qr=1
    _,p0,q0=0,0,0
    # solve p*tt - q*r = 1
    def eg(x,y):
        if y==0: return (1,0)
        u_,v_=eg(y,x%y); return (v_, u_-(x//y)*v_)
    P,Qm=eg(tt,r)  # P*tt+Qm*r=1 -> p=P, q=-Qm
    p,q=P,-Qm
    a=(q*tt+q*r-p*r)%s
    assert (a*a+a-1)%s==0
    assert unit(Jon(a,s),Sig(a-1,s))==(1,-1)
    n+=1
print(n,'random large s up to',2000**2,'ok',time.time()-t)
