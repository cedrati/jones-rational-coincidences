from collections import Counter
C=Counter(); ex=[]
for line in open('/home/claude/note45/cases/c3000_pairs.txt'):
    t,s,a,b=line.split(); s,a,b=int(s),int(a),int(b)
    if t!='JJ' or s%2: continue
    v=(s&-s); M=v  # 2-part
    one=( (a-b)%M==0 or (a*b-1)%M==0 )
    m8=(a*b)%min(8,M) == 1 if M>=4 else True
    C[('v2',v.bit_length()-1)]+=1; C[('one factor mod 2^v',one)]+=1; C[('qr=1 mod gcd(8,2^v)',m8)]+=1
    # 2-adic: is it (q-r) or (qr-1) divisible by 2^v * something?
    if not one and len(ex)<5: ex.append((s,a,b))
for k in sorted(C,key=str): print(k,C[k])
print(ex)
