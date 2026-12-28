from base import *
def show(tag,s,a,b):
    ga=gam(a,s); gb=gam(b,s)
    print(tag,s,a,b,'ga',ga,'gb',gb)
    for j in range(-3,4):
        gbj=imul(gb,Tm(j))
        for name,X in [('ga^-1 gb gbar^-1',M(inv(ga),gbj,inv(bar(ga)))),
                       ('gbar^-1 ga^-1 gb', M(inv(bar(ga)),inv(ga),gbj)),
                       ('gb ga^-1? ',M(gbj,inv(ga))),('ga gbar gb^-1',M(ga,bar(ga),inv(gbj)))]:
            if max(abs(x) for r in X for x in r)<60: print('  j',j,name,X)
for p in (3,4):
  for k in (1,2,3): show('F3 p%d k%d'%(p,k),*F3(p,k))
for n in (3,4,5): show('F1',*F1(n)); show('F2',*F2(n+1))
