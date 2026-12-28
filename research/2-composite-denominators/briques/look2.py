from lib import *
cls=[list(map(int,l.split())) for l in open('../eq12000.txt')]
for c in cls[:60]:
    s=c[0]
    print(s, ' ; '.join(f"{a}:{rcf(a,s)} / {(-inv(a,s))%s}:{rcf(-inv(a,s),s)}" for a in c[1:]))
