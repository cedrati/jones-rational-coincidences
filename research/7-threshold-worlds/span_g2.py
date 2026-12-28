"""Per world (b,n,kappa) with normalized n: class of the element that lies in Gamma_{n/b} (g, or h if the raw n is -n),
rank of span, V+ part (d), and comparison with the span of the parent matrices x_k (k with n(k)=n).
usage: python3 span_g2.py b..."""
import sys,pickle
from math import gcd
from lib import *
from kappa import key
W=pickle.load(open('worlds.pkl','rb'))
for b in map(int,sys.argv[1:]):
    M=X0(b*b);own,worlds=W[b]
    # parent matrices and their worlds (only those whose key is the world key with the same raw n)
    par={}
    for k in range(1,b):
        if gcd(k,b)>1:continue
        d=pow(-k,-1,b);x=(-k,(-k*d-1)//b,b,d);n=(d+k)%b
        if n==0:continue
        K=key(x,(d,x[1],b,-k))
        f=[0]*M.m;P=M.id(b,n);assert M.walk(x,P,f,1)==P
        par.setdefault((K,n),[]).append((k,M.coords(f)))
    print(f'b={b} g={M.g}')
    tot=[]
    for K,v in sorted(worlds.items(),key=lambda kv:-len(kv[1])):
        n=K[1];G=[];D=[]
        for x in v:
            if x['n']==n:y=x['g']
            else:
                assert x['n']==(-n)%b
                g=x['g'];p=g[2];q1=x['q1'];q=x['q2'] if x['o']==0 else pow(x['q2'],-1,p)
                d=pow(-q1,-1,p);d2=d+q-q1;y=(-q,(-q*d2-1)//p,p,d2)
            f=[0]*M.m;P=M.id(b,n);assert M.walk(y,P,f,1)==P,'h not in Gamma_t'
            G.append(M.coords(f));D.append(x['d'])
        PV=[c for kk,c in par.get((K,n),[])]+[c for kk,c in par.get((K,(-n)%b),[])]
        PV=[c for kk,c in par.get((K,n),[])]
        rg=rank(G);rp=rank(PV) if PV else 0;rgp=rank(G+PV) if PV else rg
        Dn=[d for d in D if any(d)];rd=rank(Dn) if Dn else 0
        # V+ part of [y]: compute with sigma via d? we only know d for g; report rank of d
        if len(v)>=8 or rd:
            print(f'   n={n:3d} parent {str(own.get(K,"-")):16s} orient {len(v):5d} DIFF {len(Dn):4d} rank[y]={rg:2d} rank d={rd:2d} | parents in Gamma_t: {[kk for kk,_ in par.get((K,n),[])]} rank {rp}, rank([y]+parents)={rgp}')
