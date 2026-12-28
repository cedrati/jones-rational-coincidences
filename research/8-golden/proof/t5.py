from lib import *
P=[tuple(map(int,l.split()[1:])) for l in open('js.txt')]
def orb(a,s):
    i=pow(a,-1,s); return {a%s,(-a)%s,i,(-i)%s}
G=[];NG=[]
for s,x,y in P:
    # golden test: exists a in orbit(x) golden with a-1 in orbit(y)
    g=any((a*a+a-1)%s==0 and (a-1)%s in orb(y,s) for a in orb(x,s))
    (G if g else NG).append((s,x,y))
print(len(G),len(NG))
for s,x,y in NG[:40]:
    # find representatives realising J_x = eps u^k Sigma_y exactly
    found=[]
    for a in orb(x,s):
        for b in orb(y,s):
            r=unit(Jon(a,s),Sig(b,s))
            if r: found.append((a,b,r))
    print(s,x,y,sorted(found)[:3])
