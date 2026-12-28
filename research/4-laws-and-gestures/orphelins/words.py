# emit for each pair the words (numerator,word) for both sides, for C++ input
import sys
from word import allwords
for l in open(sys.argv[1]):
    s,a,b=map(int,l.split()[:3])
    U=allwords(a,s)[:4]; V=allwords(b,s)[:4]
    print(s,a,b,len(U),len(V))
    for x,w in U+V: print(x,w)
