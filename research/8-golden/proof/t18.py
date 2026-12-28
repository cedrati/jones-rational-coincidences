from lib import *
def ev(c):
    p,q=1,0
    for x in reversed(c): p,q=x*p+q,p
    return p,q
for name,F in [('F1',lambda n,k:([n,1,n,n],[n+2,n-1,n+1])),('F2',lambda n,k:([n,n-2,1,n-2],[n-1,n+1,n-2])),('F3',lambda p,k:([p,k,1,k+p-1,1,p-1],[p,k+p+1,k,1,p-1]))]:
    for n,k in [(3,1),(4,1),(5,1),(3,2),(4,3)]:
        cJ,cS=F(n,k); s,a=ev(cJ); _,b=ev(cS)
        ai=pow(a,-1,s); bi=pow(b,-1,s)
        print(name,n,k,'s',s,'a',a,'a*',ai,'b',b,'b*',bi,'a-a*',a-ai,'b-b*',b-bi,'(a+a*+b*-b-s)',a+ai+bi-b-s, 'b-a mod s',(b-a)%s, 'ab mod s',(a*b)%s, 'a*b',(ai*b)%s)
