def N(a,s):
    t=0; x,y=s,a%s
    while y: t+=x//y; x,y=y,x%y
    return t-1
bad={'SS':0,'JJ':0,'JS':0}; n={'SS':0,'JJ':0,'JS':0}
for L in open('c3000_pairs.txt'):
    t,s,a,b=L.split(); s,a,b=int(s),int(a),int(b)
    ai,bi=pow(a,-1,s),pow(b,-1,s); n[t]+=1
    if t=='SS': ok= N(a,s)==N(b,s) and ai-a==bi-b
    if t=='JJ': ok= N(a,s)==N(b,s) and a+ai==b+bi
    if t=='JS': ok= N(b,s)==N(a,s)+1 and a+ai+bi-b==s
    bad[t]+= not ok
print('pairs',n,'violations of exact rules',bad)
