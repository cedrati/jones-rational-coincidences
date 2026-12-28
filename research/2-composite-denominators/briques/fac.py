from lib import *
from flint import fmpz_poly
import sys
cls=[list(map(int,l.split())) for l in open('../eq12000.txt')]
def cyc_str(p):
    c,fs=p.factor()
    out=[]
    for f,e in fs:
        # check cyclotomic
        name=None
        for n in range(1,400):
            if f==fmpz_poly.cyclotomic(n): name=f"Phi{n}";break
        out.append((name or f"[deg{f.degree()}]")+(f"^{e}" if e>1 else ""))
    return str(c)+"*"+"*".join(out)
for c in cls[:40]:
    s=c[0]; p=Spoly(c[1],s)
    print(s,c[1:],cyc_str(p))
