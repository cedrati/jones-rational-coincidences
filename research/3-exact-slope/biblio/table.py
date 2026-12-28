import sys; sys.path.insert(0,'.')
from test_lasker import S_ours, reg_cf, F
tab=[(24,5,11),(51,11,20),(57,13,16),(60,11,19),(63,13,20),(78,17,29),(84,19,25),(91,19,32),(99,17,28),(105,23,38),(110,19,41),(111,25,34)]
for s,a,b in tab:
    Sa=S_ours(a,s)[1]; Sb=S_ours(b,s)[1]
    ia,ib=pow(a,-1,s),pow(b,-1,s)
    print(s,a,b,'S equal:',Sa==Sb,'deg',Sa.degree(),Sb.degree(),'a*-a',ia-a,ib-b,'s|(a-b)(ab+1):',((a-b)*(a*b+1))%s==0, 's/3 mod 9:', (s//3)%9 if s%3==0 else None)
