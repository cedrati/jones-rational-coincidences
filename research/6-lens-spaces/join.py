import gzip, itertools
from collections import defaultdict
def cls(p,x):
    x%=p; i=pow(x,-1,p); return min(x,p-x,i,p-i)
tw=defaultdict(set)
for line in gzip.open('/home/claude/jones/census/coincidences.txt.gz','rt'):
    a=[int(t) for t in line.split()]; p=a[0]
    if p>=3000: continue
    for q,r in itertools.combinations(a[1:],2): tw[p].add(frozenset((cls(p,q),cls(p,r))))
twe=defaultdict(set)
for line in open('/home/claude/note45/cases/c3000_pairs.txt'):
    t,s,a,b=line.split(); s,a,b=int(s),int(a),int(b)
    if t=='JJ': twe[s].add(frozenset((cls(s,a),cls(s,b))))
odd_check=sum(len(v) for p,v in twe.items() if p%2), sum(len(v) for v in tw.values())
print('odd twin class-pairs: from c3000 JJ, from census', odd_check)
tot={'odd':[0]*5,'even':[0]*5}
pmaxratio=[]
for line in open('lenspairs_3000.txt'):
    p,nr,he,A,Ahe,Ano=map(int,line.split())
    k='odd' if p%2 else 'even'
    T=len(tw[p]) if p%2 else len(twe[p])
    for i,v in enumerate((he,A,Ahe,Ano,T)): tot[k][i]+=v
    if T: pmaxratio.append((T/A,p,T,A,he))
for k in tot:
    he,A,Ahe,Ano,T=tot[k]
    print(k,'h.e.-nonhomeo class pairs=',he,' NoteA pairs=',A,' NoteA&he=',Ahe,' NoteA&not he=',Ano,' twins=',T,
          ' twins/he=%.2e twins/NoteA=%.3f NoteA/he=%.3e'%(T/he,T/max(A,1),A/he))
pmaxratio.sort(reverse=True); print('top T/A:',pmaxratio[:5])
import statistics
