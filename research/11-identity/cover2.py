import pickle
from collections import Counter
from lam import *
exec(open('f4sym.py').read().split('# integer check')[0].split('u,X,Y=')[0])
def iword(c,even):
    Mx=M(S_)
    for i,ci in enumerate(c):
        Mx=M(Mx,Tm(-ci),inv(S_)) if i%2==0 else M(Mx,Tm(ci),S_)
    return M(Mx,Tm(1)) if even else Mx
fam={}; okn=0; tot=0
for n in range(2,45):
    for x in range(0,n):
        ga=iword([n,1,x,n-1-x,1,n],True); gb=iword([n+1,n-1-x,1,x,n+1],False)
        s=ga[1][0]; tot+=1
        okn+= ga==gam(ga[0][0],s) and gb==gam(gb[0][0],s) and gb[1][0]==s
        if s<3000: fam[(s,norm(Jon(ga[0][0],s)))]='F4'
for q in range(2,40):
    ga=iword([q,q+1,1,q,q-1,q+2],True); gb=iword([q,q+3,q-1,q,q+2],False)
    s=ga[1][0]; tot+=1
    okn+= ga==gam(ga[0][0],s) and gb==gam(gb[0][0],s) and gb[1][0]==s
    if s<3000: fam.setdefault((s,norm(Jon(ga[0][0],s))),'F5')
print('words = normalised gamma:',okn,'/',tot)
# numeric JS on normalised gammas for F4/F5 (independent of words)
C=pickle.load(open('census3.pkl','rb'))
cnt=Counter(); left=[]
for key,L in C.items():
    gold=any(r['gold'] for r in L); f123=any(r['fam'] for r in L); tor=any(r['tor'] for r in L)
    f45=fam.get(key)
    cnt[('gold' if gold else 'nong', 'F123' if f123 else '-', f45 or '-', 'tor' if tor else 'nontor')]+=1
for k,v in sorted(cnt.items()): print(k,v)
print('F4/F5 keys <3000 :',len(fam))
f4k=set(); f5k=set()
for n in range(2,45):
    for x in range(0,n):
        ga=iword([n,1,x,n-1-x,1,n],True); s=ga[1][0]
        if s<3000: f4k.add((s,norm(Jon(ga[0][0],s))))
for q in range(2,40):
    ga=iword([q,q+1,1,q,q-1,q+2],True); s=ga[1][0]
    if s<3000: f5k.add((s,norm(Jon(ga[0][0],s))))
print('F4',len(f4k),'F5',len(f5k),'F4&F5',len(f4k&f5k),'F5 in census',len(f5k&set(C)),'F4 in census',len(f4k&set(C)))
print(sorted(k[0] for k in f5k))
def mk(s,a):
    j=Jon(a,s); return (s,min(norm(j),norm(prime(j))))
CK={}
for key,L in C.items():
    r=L[0]; CK[mk(r['s'],r['a'])]=key
f4m=set(); f5m=set()
for n in range(2,45):
    for x in range(0,n):
        ga=iword([n,1,x,n-1-x,1,n],True); s=ga[1][0]
        if s<3000: f4m.add(mk(s,ga[0][0]))
for q in range(2,40):
    ga=iword([q,q+1,1,q,q-1,q+2],True); s=ga[1][0]
    if s<3000: f5m.add(mk(s,ga[0][0]))
print('mirror-inv: F4',len(f4m),'in census',len(f4m&set(CK)),' F5',len(f5m),'in census',len(f5m&set(CK)))
cnt=Counter()
for mkey,key in CK.items():
    L=C[key]; gold=any(r['gold'] for r in L); f123=any(r['fam'] for r in L); tor=any(r['tor'] for r in L)
    lab='F4' if mkey in f4m else ('F5' if mkey in f5m else '-')
    cnt[('gold' if gold else 'nong','F123' if f123 else '-',lab,'tor' if tor else 'nontor')]+=1
for k,v in sorted(cnt.items()): print(k,v)
print(len(CK),len(C))
