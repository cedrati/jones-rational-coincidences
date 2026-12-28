"""Label definition (shared by label_train.py and label_test.py).
pair blocked  <=> obstruction/results.txt line has 2 tokens, both DIFF (note C test, both orientations).
A pair belongs to world K if one of its two orientations has key K (keys.pkl).
BLOCKING      : >=1 blocked pair in K.
NON-BLOCKING  : >=N0 pairs in K and none blocked.
UNDETERMINED  : otherwise.   Also returns the label restricted to pairs with p > PMIN ('future' label)."""
import pickle
N0=5
def load():
    Kz=pickle.load(open('keys.pkl','rb'));B={}
    for l in open('/home/claude/jones/twins/obstruction/results.txt'):
        a,t=l.split('|');k=tuple(map(int,a.split()));t=t.split();B[k]=(len(t)==2 and all('DIFF' in x for x in t))
    assert set(B)==set(Kz)
    return Kz,B
def labels(worlds,pmin=0):
    Kz,B=load();W=set(worlds);np={K:0 for K in W};nb={K:0 for K in W};first={K:None for K in W}
    for k,Ks in Kz.items():
        if k[0]<=pmin:continue
        for K in set(Ks):
            if K in W:
                np[K]+=1
                if B[k]:
                    nb[K]+=1
                    if first[K] is None or k[0]<first[K]:first[K]=k[0]
    lab={K:('BLOCKING' if nb[K] else ('NON-BLOCKING' if np[K]>=N0 else 'UNDETERMINED')) for K in W}
    return lab,np,nb,first
