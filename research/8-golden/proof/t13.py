from lib import *
def cf(p,q):
    o=[]
    while q: o.append(p//q); p,q=q,p%q
    return o
for s in range(5,400):
    for a in golden_roots(s):
        if a< s-a-1 :
            print(s,a,cf(s,a),'|',a-1,cf(s,a-1), '| a+1',cf(s,a+1),'| a+2',cf(s,(a+2)%s))
