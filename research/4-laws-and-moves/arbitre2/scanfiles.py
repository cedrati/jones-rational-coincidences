import sys,os
from sympy import factorint
grp={}
for l in open('/home/claude/jones/twins/obstruction/pairs.txt'):
    p,q1,q2=map(int,l.split()[:3]); fa=factorint(p)
    if len(fa)==2 and all(e==1 for e in fa.values()):
        m=min(fa); grp[(p,q1,q2)]='17' if m==17 else ('>=23' if m>=23 else 'small')
for path in sys.argv[1:]:
    try:
        c={};tot=0
        for l in open(path,errors='ignore'):
            if '|' not in l: continue
            a,b=l.split('|',1); x=a.split()
            if len(x)<3: continue
            try: k=tuple(map(int,x[:3]))
            except: continue
            g=grp.get(k)
            if not g: continue
            tot+=1
            toks=b.split(); nd=sum(('DIFF' in t) or t.startswith('D') for t in toks); ns=sum('same' in t for t in toks)
            for key,v in [('anyD',nd>0),('noSame',ns==0 and len(toks)>0),('allD',nd==len(toks) and nd>0),('nD',nd)]:
                c[(g,key)]=c.get((g,key),0)+v
        if tot: print(path,tot,{k:v for k,v in sorted(c.items()) if k[0]!='small'})
    except Exception as e: pass
