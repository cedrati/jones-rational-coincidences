"""usage: python3 pairs.py coincidences.txt.gz > pairs.txt   (all the pairs of twins, one per line)"""
import sys,gzip
for l in gzip.open(sys.argv[1],'rt'):
    if l[0].isdigit():
        p,*Q=map(int,l.split())
        for i in range(len(Q)):
            for j in range(i+1,len(Q)):print(p,Q[i],Q[j])
