import sympy as sp, sys
sys.path.insert(0,'/home/claude/note50_doree')
from lib import gam
exec(open('sym1.py').read().split('P,K=X,Y')[0])
p,k=sp.symbols('p k',integer=True)
def IT(n): return sp.Matrix([[1,n],[0,1]])
def igamJ(c):
    M=S
    for i,ci in enumerate(c):
        M=M*IT(-ci if i%2==0 else ci)*(Si if i%2==0 else S)
    return M*IT(1)
def igamS(c):
    M=sp.eye(2)
    for i,ci in enumerate(c):
        M=M*(S*IT(-ci)*Si if i%2==0 else IT(ci))
    return M
A=sp.expand(igamJ([p,k,1,k+p-1,1,p-1])); B=sp.expand(igamS([p,k+p+1,k,1,p-1]))
print('gamma_J=',A); print('gamma_S=',B)
print('s factor', sp.factor(A[1,0]))
print('b-a', sp.expand(B[0,0]-A[0,0]))
print('tr J',sp.factor(A.trace()), 'trS',sp.factor(B.trace()))
print('a*-a',sp.factor(A[1,1]-A[0,0]),' b*-b', sp.factor(B[1,1]-B[0,0]))
bad=0
for pp in range(2,15):
  for kk in range(1,15):
    a=A.subs({p:pp,k:kk}); b=B.subs({p:pp,k:kk})
    s=int(a[1,0]); 
    if tuple(map(tuple,a.tolist()))!=gam(int(a[0,0]),s) or tuple(map(tuple,b.tolist()))!=gam(int(b[0,0]),s): bad+=1
print('mismatch with normalized gam:',bad)
