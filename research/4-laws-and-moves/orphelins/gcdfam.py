import ast, math, collections
def imat(w):
    a,b,c,d=1,0,0,1
    for ch in w:
        if ch=='R': a,b,c,d=a,a+b,c,c+d
        else: a,b,c,d=a+b,b,c+d,d
    return a,b,c,d
def sden(w,last): M=imat(w); return M[2] if last=='L' else M[3]
st=collections.Counter(); ex=[]
for l in open('p_all.txt'):
    t=l.split(' ',3)
    if t[3].strip()=='None': continue
    xa,u,i,j,xb,v,k,l2,rel=ast.literal_eval(t[3])
    s0=sden(u[:i]+u[j:],u[-1]); s1=int(t[0]); s2=sden(u[:j]+u[i:j]+u[j:],u[-1])
    g=math.gcd(math.gcd(s0,s1),s2); st[g>1]+=1
    if g==1 and len(ex)<5: ex.append((t[0],s0,s2))
print('single-block t=1 families: gcd(s0,s1,s2)>1 ?',dict(st),ex)
st=collections.Counter()
for f in ('verified_ins_p2.txt','verified_ins13.txt','verified_ins15.txt'):
    for l in open(f):
        t=l.split()
        if t[0]!='INS': continue
        s,a,b,xa,u,i,B,xb,v,k,B2=t[1:]; i=int(i)
        s0=int(s); s1=sden(u[:i]+B+u[i:],u[-1]); s2=sden(u[:i]+B+B+u[i:],u[-1])
        st[math.gcd(math.gcd(s0,s1),s2)>1]+=1
print('insertion families:',dict(st))
