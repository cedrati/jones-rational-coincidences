exec(open('eng.py').read())
p,k,n=sp.symbols('p k n'); X,Y,Nn=sp.symbols('X Y N')
w=sp.Matrix([1,-d]); e1=sp.Matrix([1,0])
for name,cJ,cS,sy in [('F3',[p,k,1,k+p-1,1,p-1],[p,k+p+1,k,1,p-1],{p:X,k:Y}),
                      ('F1',[n,1,n,n],[n+2,n-1,n+1],{n:Nn}),
                      ('F2',[n,n-2,1,n-2],[n-1,n+1,n-2],{n:Nn})]:
    GJ,GS,IJ,IS,J,Sg=analyse(cJ,cS,None,sy)
    r=sp.factor(sp.simplify(J/Sg))
    print(name,'s=',sp.factor(IJ[1,0]),sp.factor(IS[1,0]),'a=',IJ[0,0],'b=',IS[0,0],' J/Sig=',r)
    if r==1/u:
        v=sp.simplify(GJ*w-GS*e1/u); print('  defect',[sp.factor(x) for x in v])
    # mirror test
    Sp=Sg.subs(u,1/u); print('  J/Sig\' =',sp.factor(sp.simplify(J/Sp)))
