from collections import defaultdict
def orb(a,s):
    a%=s; i=pow(a,-1,s); return min(a,s-a,i,s-i)
E=defaultdict(list)
for L in open('c3000_pairs.txt'):
    t,s,a,b=L.split(); s,a,b=int(s),int(a),int(b)
    X={'SS':('S','S'),'JJ':('J','J'),'JS':('J','S')}[t]
    E[s].append(((X[0],orb(a,s)),(X[1],orb(b,s)),t))
mixed=[]; stat=defaultdict(int)
for s,es in sorted(E.items()):
    par={}
    def f(x):
        par.setdefault(x,x)
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for u,v,t in es: par[f(u)]=f(v)
    cl=defaultdict(set)
    for x in list(par): cl[f(x)].add(x)
    for c in cl.values():
        nS=sum(1 for x in c if x[0]=='S'); nJ=len(c)-nS
        stat[(nJ,nS)]+=1
        if nS and nJ and (nS>1 or nJ>1): mixed.append((s,sorted(c)))
print('class shapes (#J orbits,#S orbits):',dict(sorted(stat.items())))
print('mixed classes with >2 members:',len(mixed)); 
for m in mixed[:15]: print(m)
s_js=sorted({s for s in E if any(t=='JS' for _,_,t in E[s])})
print('JS s mod 6:',{r:sum(1 for s in s_js if s%6==r) for r in range(6)})
print('JS s mod 5:',{r:sum(1 for s in s_js if s%5==r) for r in range(5)})
print('JS s mod 8:',{r:sum(1 for s in s_js if s%8==r) for r in range(8)})
import sympy
print('JS s first 40:',s_js[:40])
print('prime JS s:',sum(1 for s in s_js if sympy.isprime(s)),'of',len(s_js))
