"""Cross-check: every census orientation with p<=C0 whose key is a target world must appear in the probe output; parents too."""
import pickle,sys
C0=int(sys.argv[1]);Kz=pickle.load(open('keys.pkl','rb'));U=pickle.load(open('units.pkl','rb'))
S=set()
for l in open(f'probe_{C0}.txt'):
    b,n,k,c,a,nr=map(int,l.split());S.add(((b,n,k),c,a))
miss=tot=0
for (p,q1,q2),Ks in Kz.items():
    if p>C0:continue
    for K in Ks:
        if K in U:
            tot+=1
            if (K,p,(-q1)%p) not in S:miss+=1
pm=pt=0
for K,u in U.items():
    if K[0]%2==0:continue
    for c,q in u['parents']:
        if c<=C0:pt+=1;pm+=((K,c,(-q)%c) not in S)
print('census orientations checked',tot,'missing',miss,'| parents checked',pt,'missing',pm)
