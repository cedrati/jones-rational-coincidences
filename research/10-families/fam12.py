import sys; sys.path.insert(0,'/home/claude/note50_doree')
from lib import gam
exec(open('eng.py').read())
n=sp.symbols('n')
for name,cJ,cS,rng in [('F1',[n,1,n,n],[n+2,n-1,n+1],range(2,30)),('F2',[n,n-2,1,n-2],[n-1,n+1,n-2],range(3,30))]:
    IJ=ev(word(cJ),None,True); IS=ev(word(cS),None,True)
    print(name,'wJ',word(cJ),'\n   wS',word(cS)); print('  IJ',IJ.tolist(),'\n  IS',IS.tolist())
    bad=[nn for nn in rng if tuple(map(tuple,IJ.subs(n,nn).tolist()))!=gam(int(IJ[0,0].subs(n,nn)),int(IJ[1,0].subs(n,nn))) or tuple(map(tuple,IS.subs(n,nn).tolist()))!=gam(int(IS[0,0].subs(n,nn)),int(IS[1,0].subs(n,nn)))]
    print('  non normalises pour n=',bad)
