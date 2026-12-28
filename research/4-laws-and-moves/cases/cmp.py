import gzip
def orb(a,s):
    a%=s; i=pow(a,-1,s); return min(a,s-a,i,s-i)
def pairs_from_lines(lines,smax,oddonly=False):
    P=set()
    for L in lines:
        t=L.split(); s=int(t[0])
        if s>=smax: continue
        xs=[orb(abs(int(x)),s) for x in t[1:]]
        for i in range(len(xs)):
            for j in range(i+1,len(xs)):
                if xs[i]!=xs[j]: P.add((s,min(xs[i],xs[j]),max(xs[i],xs[j])))
    return P
SM=3000
mine={'SS':set(),'JJ':set(),'JS':set()}
for L in open('c3000_pairs.txt'):
    t,s,a,b=L.split(); s,a,b=int(s),int(a),int(b)
    o1,o2=orb(a,s),orb(b,s)
    if t in('SS','JJ'): o1,o2=min(o1,o2),max(o1,o2)
    mine[t].add((s,o1,o2))
dS=pairs_from_lines(open('/home/claude/note43_composes/eq12000.txt'),SM)
dJ=pairs_from_lines(gzip.open('/home/claude/jones/census/coincidences.txt.gz','rt'),SM)
print('SS mine',len(mine['SS']),'data',len(dS),'mine-data',len(mine['SS']-dS),'data-mine',len(dS-mine['SS']))
mJodd={x for x in mine['JJ'] if x[0]%2}
print('JJ mine',len(mine['JJ']),'odd',len(mJodd),'data',len(dJ),'odd mine-data',len(mJodd-dJ),'data-mine',len(dJ-mJodd))
print('JJ even s (links) first:',sorted(x for x in mine['JJ'] if x[0]%2==0)[:8])
print('JS count',len(mine['JS']),'odd s',sum(1 for x in mine['JS'] if x[0]%2),' first:',sorted(mine['JS'])[:12])
# both SS and JJ for same orbit pair
print('SS&JJ same orbit pair:',sorted(mine['SS']&mine['JJ'])[:20], len(mine['SS']&mine['JJ']))
import collections
sS={x[0] for x in mine['SS']}; sJ={x[0] for x in mine['JJ']}; sM={x[0] for x in mine['JS']}
print('#s with SS',len(sS),'JJ',len(sJ),'JS',len(sM),'SS&JJ',len(sS&sJ),'JS&SS',len(sM&sS),'JS&JJ',len(sM&sJ))
