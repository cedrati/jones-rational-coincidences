import pickle
from collections import Counter
from e5 import cf
C=pickle.load(open('census3.pkl','rb'))
cnt=Counter(); bad=[]
rows=[]
for key,L in C.items():
    gold=any(r['gold'] for r in L); fam=any(r['fam'] for r in L)
    for r in L:
        if r['tor'] and abs(r['m'])>=2:
            M=abs(r['m']); rr=r['s']%M
            ok= rr in (1,M-1)
            cnt[ok]+=1
            if not ok: bad.append(r)
    if not gold and not fam and any(r['tor'] for r in L):
        r=min([r for r in L if r['tor']],key=lambda r:abs(r['m']))
        rows.append((r['s'],r['a'],r['b'],r['m'],r['tor'][0],r['tor'][2],cf(r['s'],r['a']),cf(r['s'],r['b'])))
print('torus pairs |m|>=2 with s=+-1 mod m:',cnt)
rows.sort()
for x in rows: print(x)
