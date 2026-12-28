import sys, random
from lib import rcf, inv
from collections import Counter
def frac(cf):  # [0;cf] -> (num,den) via ints
    p0,p1=1,0; q0,q1=0,1   # convergents h,k
    h_1,h0=0,1; k_1,k0=1,0
    for a in cf: h_1,h0=h0,a*h0+h_1; k_1,k0=k0,a*k0+k_1
    # [0;cf] = 1/[cf] : [cf] = h0/k0
    return k0,h0
def forms(cf):
    if not cf: return []
    out=[cf]
    if cf[-1]>1: out.append(cf[:-1]+[cf[-1]-1,1])
    elif len(cf)>1: out.append(cf[:-2]+[cf[-2]+1])
    return out
def comp(X):
    n,d=frac(X); n2=d-n
    return rcf(n2,d) if n2>0 else []
def variants(X):
    out=[]
    out+= [('id',f) for f in forms(X)]
    out+= [('c',f) for f in forms(comp(X))]
    out+= [('r',f) for f in forms(X[::-1])]
    out+= [('cr',f) for f in forms(comp(X)[::-1])]
    return out
cls=[list(map(int,l.split())) for l in open(sys.argv[1])]
pairs=[(c[0],c[i],c[j]) for c in cls for i in range(1,len(c)) for j in range(i+1,len(c))]
random.seed(int(sys.argv[2])); sample=random.sample(pairs,int(sys.argv[3])) if int(sys.argv[3])<len(pairs) else pairs
MAXM=int(sys.argv[5]); st=Counter(); rulestat=Counter(); out=open(sys.argv[4],'w')
for s,a,b in sample:
    target={b%s,(-inv(b,s))%s}; found=None
    for x in (a,(-inv(a,s))%s):
      if found: break
      for u in forms(rcf(x,s)):
        if found: break
        for L in range(1,MAXM+1):
         if found: break
         for i in range(1,len(u)-L):
          A=u[:i]; M=u[i:i+L]; B=u[i+L:]
          VA=variants(A); VB=variants(B); VM=[('id',M)] if L==1 else [('id',M),('r',M[::-1])]
          for km,FM in VM:
           for kb,FB in VB:
            for ka,FA in VA:
              for order in ('BA','AB'):
                w=FB+FM+FA if order=='BA' else FA+FM+FB
                n,d=frac(w)
                if d==s and n%s in target: found=(L,km,order,kb,ka); break
              if found: break
            if found: break
           if found: break
          if found: break
    st[bool(found)]+=1
    if found: rulestat[found]+=1
    out.write(f"{s} {a} {b} {found}\n")
print(st); print(rulestat.most_common(12))
