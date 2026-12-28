import sympy as sp
u=sp.symbols('u'); d=u-1/u
S=sp.Matrix([[0,-1],[1,0]]); Si=S.inv()
def RT(m): return sp.Matrix([[m,(m-1/m)/d],[0,1/m]])
def IT(n): return sp.Matrix([[1,n],[0,1]])
def word(c):
    """normalized gamma for s/a=[c0;c1..] as list of ('T',exp) / 'S' / 'Si' """
    c=list(c)
    if len(c)%2==1:   # gamma = R Pi
        w=[]
        for i,ci in enumerate(c):
            w+= ['S',('T',-ci),'Si'] if i%2==0 else [('T',ci)]
        return w
    w=['S']
    for i,ci in enumerate(c):
        w+=[('T',-ci if i%2==0 else ci), 'Si' if i%2==0 else 'S']
    return w+[('T',1)]
def ev(w,mono,intg=False):
    M=sp.eye(2)
    for x in w:
        if x=='S': M=M*S
        elif x=='Si': M=M*Si
        else: M=M*(IT(x[1]) if intg else RT(mono(x[1])))
    return sp.expand(M) if intg else M
def Jf(G): return (G*RT(u)).trace()-u*G.trace()
def analyse(cJ,cS,syms,subsmono):
    """syms: integer symbols; subsmono: dict sym->monomial symbol"""
    mono=lambda e: sp.powsimp(sp.expand_power_exp(u**e)).subs({u**s_:m for s_,m in subsmono.items()})
    def mono(e):
        e=sp.expand(e); r=sp.Integer(1)
        for t in sp.Add.make_args(e):
            co,rest=t.as_coeff_Mul()
            if rest==1: r*=u**co
            else: r*=subsmono[rest]**co
        return r
    GJ=ev(word(cJ),mono); GS=ev(word(cS),mono)
    IJ=ev(word(cJ),None,True); IS=ev(word(cS),None,True)
    J=sp.factor(sp.simplify(Jf(GJ))); Sg=sp.factor(sp.simplify(GS[1,0]))
    return GJ,GS,IJ,IS,J,Sg
