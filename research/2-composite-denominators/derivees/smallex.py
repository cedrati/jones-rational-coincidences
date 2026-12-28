from rho import *
found={}
for s in range(3,700):
    L=[a for a in range(1,s) if gcd(a,s)==1]
    I={a:inv(a,s) for a in L}
    reps=[a for a in L if a<= (s-I[a])%s]
    info={}
    for a in reps:
        info[a]=None
    def get(a):
        if info[a] is None:
            p=Spoly(a,s); N=len(p)-1; info[a]=(p,N,I[a]-a)
        return info[a]
    for i,a in enumerate(reps):
        for b in reps[:i]:
            if ((I[a]-a)-(I[b]-b))%s: continue
            pa,Na,ta=get(a); pb,Nb,tb=get(b)
            if pa==pb: continue
            if ta!=tb and Na==Nb and (a*b-1)%s and 'fail_ii' not in found: found['fail_ii']=(s,b,a,Na,Nb,ta,tb)
            if ta==tb and Na!=Nb and 'fail_i_only' not in found: found['fail_i_only']=(s,b,a,Na,Nb,ta)
            if ta==tb and Na==Nb and 'pass_i_ii' not in found:
                found['pass_i_ii']=(s,b,a,Na,ta,'s22 eq',s22(a,s)==s22(b,s))
    if len(found)==3: break
for k,v in found.items(): print(k,v)
