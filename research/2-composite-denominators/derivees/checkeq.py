from rho import *
import sys
nl=0;bad=0;dedeq=0;dedopp=0;dedother=0;pairs=0
for line in open('research/2-composite-denominators/eq3000.txt'):
    v=list(map(int,line.split())); s=v[0]; A=v[1:]; nl+=1
    inv_={}
    data=[]
    for a in A:
        p=Spoly(a,s); N=len(p)-1; ai=inv(a,s)
        data.append((a,p,N,ai-a,s22(a,s),ded(a,s)))
    for i in range(len(data)):
        for j in range(i):
            pairs+=1
            x,y=data[i],data[j]
            if not (x[1]==y[1] and x[2]==y[2] and x[3]==y[3] and x[4]==y[4]): bad+=1; print('BAD',s,x[0],y[0])
            if x[5]==y[5]: dedeq+=1
            elif x[5]==-y[5]: dedopp+=1
            else: dedother+=1
print('classes',nl,'pairs',pairs,'violations',bad,'| classical ded: equal',dedeq,'opposite',dedopp,'other',dedother)
