// Independent audit program (written from scratch).
// S_{a/s}: lower-left entry of prod M(c_i), negative CF of 1+a/s, M(c)=([c]_q,-q^{c-1};1,0).
// Computed via regular CF of a/s: 1+a/s=[1;b1..bL] (L odd, last rewritten), negative CF =
//  2, 2^{b1-1}, b2+2, 2^{b3-1}, ..., 2^{bL-1};  M(2)^k = ([k+1], -q[k]; [k], -q[k-1]).
// Modes:
//  exact A B      : exact integer polynomials for all a, s in [A,B): checks claim 1 (+ direct digit recursion
//                   cross-check for s<400), exact equality classes -> prints them; stats.
//  scan A B full  : hashes (2 points mod 2^61-1) + N + a* + jets (order 4, int128) ; pair statistics;
//                   prints classes of equal hash to stdout (verified exactly later), stats to stderr.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef __int128 I; typedef unsigned long long u; typedef unsigned __int128 U;
const u P=(1ull<<61)-1; static inline u mul(u a,u b){U t=(U)a*b;u r=(u)(t&P)+(u)(t>>61);return r>=P?r-P:r;}
static inline u add(u a,u b){u r=a+b;return r>=P?r-P:r;} static inline u sub(u a,u b){return a>=b?a-b:a+P-b;}
string i2s(I x){if(x==0)return "0";bool n=x<0;if(n)x=-x;string r;while(x){r+=char('0'+(int)(x%10));x/=10;}if(n)r+='-';reverse(r.begin(),r.end());return r;}
vector<int> rcf(int a,int s){vector<int> b;ll x=s,y=a;while(y){b.push_back(x/y);ll t=x%y;x=y;y=t;}return b;} // a/s=[0;b...]
vector<int> blocksb(int a,int s){vector<int> b=rcf(a,s);if(b.size()%2==0){b.back()-=1;b.push_back(1);}return b;}
int inv(int a,int s){ll o=a,m=s,x0=1,x1=0;while(m){ll q=o/m;ll t=o-q*m;o=m;m=t;t=x0-q*x1;x0=x1;x1=t;}return (int)(((x0%s)+s)%s);}
// ---------- exact polynomials ----------
typedef vector<ll> Po;
Po qint_mul(const Po&p,int k){ // [k]_q * p, k>=0
  if(k==0)return Po{0}; Po r(p.size()+k-1,0); ll run=0; for(size_t i=0;i<r.size();i++){ if(i<p.size())run+=p[i]; if(i>=(size_t)k && i-k<p.size())run-=p[i-k]; r[i]=run;} return r;}
Po shift(const Po&p,int k){Po r(p.size()+k,0);for(size_t i=0;i<p.size();i++)r[i+k]=p[i];return r;}
Po padd(const Po&a,const Po&b,int sg){Po r(max(a.size(),b.size()),0);for(size_t i=0;i<a.size();i++)r[i]+=a[i];for(size_t i=0;i<b.size();i++)r[i]+=sg*b[i];while(r.size()>1&&r.back()==0)r.pop_back();return r;}
Po Sexact(int a,int s){ vector<int> b=blocksb(a,s); Po v0{1},v1{0}; // bottom row of M(2)
  for(size_t i=0;i<b.size();i++){ if(i%2==0){int k=b[i]-1; if(k==0)continue;
      // (v0,v1)*([k+1], -q[k]; [k], -q[k-1])
      Po n0=padd(qint_mul(v0,k+1),qint_mul(v1,k),1); Po n1=padd(shift(qint_mul(v0,k),1),shift(qint_mul(v1,k-1),1),1); for(auto&x:n1)x=-x; v0=n0;v1=n1;}
    else {int c=b[i]+2; Po n0=padd(qint_mul(v0,c),v1,1); Po n1=shift(v0,c-1); for(auto&x:n1)x=-x; v0=n0;v1=n1;} }
  return v0;}
vector<int> negcf(int a,int s){ll r=a+s,t=s;vector<int>c;while(t){ll k=(r+t-1)/t;c.push_back((int)k);ll z=k*t-r;r=t;t=z;}return c;}
Po Sdirect(int a,int s){ // R_j recursion of report P1 written independently: S = bottom-left of prod M(c)
  vector<int> c=negcf(a,s); Po A{1},B{0},C{0},D{1}; // running product M
  for(int k:c){ // M*M(k): new col1 = col1*[k] + col2 ; new col2 = -q^{k-1} col1
    Po nA=padd(qint_mul(A,k),B,1),nC=padd(qint_mul(C,k),D,1); Po nB=shift(A,k-1),nD=shift(C,k-1);for(auto&x:nB)x=-x;for(auto&x:nD)x=-x; A=nA;B=nB;C=nC;D=nD;}
  return C;}
// ---------- jets at q=1+h, order 4 ----------
typedef array<I,5> Jt; I Cb[20010][6];
Jt jmul(const Jt&x,const Jt&y){Jt r{};for(int i=0;i<5;i++)for(int j=0;i+j<5;j++)r[i+j]+=x[i]*y[j];return r;}
Jt jq(int k){Jt r;for(int m=0;m<5;m++)r[m]=Cb[k][m];return r;}            // q^k
Jt jbr(int k){Jt r;for(int m=0;m<5;m++)r[m]=Cb[k][m+1];return r;}        // [k]
Jt jets(int a,int s){vector<int> b=blocksb(a,s); Jt v0{},v1{}; v0[0]=1;
  for(size_t i=0;i<b.size();i++){ if(i%2==0){int k=b[i]-1; if(k==0)continue;
      Jt K1=jbr(k+1),K0=jbr(k),qK=jbr(k+1),qKm=jbr(k); qK[0]-=1; qKm[0]-=1; // q[k]=[k+1]-1
      Jt n0=jmul(v0,K1),t=jmul(v1,K0);for(int m=0;m<5;m++)n0[m]+=t[m];
      Jt n1=jmul(v0,qK),t2=jmul(v1,qKm);for(int m=0;m<5;m++)n1[m]=-(n1[m]+t2[m]); v0=n0;v1=n1;}
    else{int c=b[i]+2; Jt n0=jmul(v0,jbr(c));for(int m=0;m<5;m++)n0[m]+=v1[m]; Jt n1=jmul(v0,jq(c-1));for(int m=0;m<5;m++)n1[m]=-n1[m]; v0=n0;v1=n1;}}
  return v0;}
// sigma_k = sum_j c_j (2j-N)^k from falling moments F_m = m! d_m
array<I,5> sigmas(const Jt&d,int N){ I F[5];I f=1;for(int m=0;m<5;m++){if(m)f*=m;F[m]=f*d[m];}
  I St[5][5]={{1,0,0,0,0},{0,1,0,0,0},{0,1,1,0,0},{0,1,3,1,0},{0,1,7,6,1}}; I mu[5];for(int k=0;k<5;k++){mu[k]=0;for(int m=0;m<=k;m++)mu[k]+=St[k][m]*F[m];}
  array<I,5> sg; for(int k=0;k<5;k++){I r=0;I bin=1;for(int i=0;i<=k;i++){ if(i)bin=bin*(k-i+1)/i; I t=bin*mu[i];for(int e=0;e<i;e++)t*=2;for(int e=0;e<k-i;e++)t*=-N;r+=t;} sg[k]=r;} return sg;}
// ---------- hashing ----------
u X[2]={0x1d2c3b4a59687ull%P,0x7a6b5c4d3e2f1ull%P}; vector<u> pw[2],qi[2];
array<u,2> hsh(int a,int s){vector<int> b=blocksb(a,s);array<u,2> res;
  for(int e=0;e<2;e++){u v0=1,v1=0;const vector<u>&W=pw[e],&Q=qi[e];
    for(size_t i=0;i<b.size();i++){ if(i%2==0){int k=b[i]-1;if(!k)continue; u qk=sub(Q[k+1],1),qk1=sub(Q[k],1);
        u n0=add(mul(v0,Q[k+1]),mul(v1,Q[k])); u n1=sub(0,add(mul(v0,qk),mul(v1,qk1))); v0=n0;v1=n1;}
      else{int c=b[i]+2; u n0=add(mul(v0,Q[c]),v1); u n1=sub(0,mul(v0,W[c-1])); v0=n0;v1=n1;}}
    res[e]=v0;} return res;}
int main(int argc,char**argv){ string mode=argv[1]; int A=atoi(argv[2]),B=atoi(argv[3]); bool full=argc>4;
  for(int n=0;n<20010;n++){Cb[n][0]=1;for(int k=1;k<6;k++)Cb[n][k]=(n==0)?0:Cb[n-1][k]+Cb[n-1][k-1];}
  for(int e=0;e<2;e++){pw[e].assign(B+5,1);qi[e].assign(B+5,0);for(int i=1;i<B+5;i++){pw[e][i]=mul(pw[e][i-1],X[e]);qi[e][i]=add(qi[e][i-1],pw[e][i-1]);}}
  if(mode=="verify"){ // stdin: classes "s a1 a2 ..." ; exact check that all members have equal S
    char buf[1<<16]; ll ncl=0,bad=0,np=0; while(fgets(buf,sizeof buf,stdin)){ istringstream is(buf); int s; is>>s; vector<int> v;int x;while(is>>x)v.push_back(x);
      Po S0=Sexact(v[0],s); ncl++; for(size_t i=1;i<v.size();i++){np++; if(Sexact(v[i],s)!=S0){bad++;fprintf(stderr,"MISMATCH %d %d %d\n",s,v[0],v[i]);}
        int a=v[0],b=v[i]; if(a==b||((ll)a*b+1)%s==0){bad++;fprintf(stderr,"TRIVIAL %d %d %d\n",s,a,b);} } }
    fprintf(stderr,"verify: classes %lld, member comparisons %lld, failures %lld\n",ncl,np,bad); return 0;}
  if(mode=="exact"){ ll nf=0,bad1=0,badN1=0,badN2=0,badD=0,badmono=0,baddir=0,badjet=0,badhash=0; ll allowed=0,eqcnt=0,eqNsig=0,eqout=0;
    for(int s=A;s<B;s++){ vector<int> K; map<Po,vector<int>> H; map<int,vector<int>> G; map<pair<int,int>,vector<int>> NS;
      for(int a=1;a<s;a++){ if(__gcd(a,s)!=1)continue; nf++; Po S=Sexact(a,s); int N=(int)S.size()-1; int as=inv(a,s);
        ll S1=0,S1d=0;for(int j=0;j<=N;j++){S1+=S[j];S1d+=(ll)j*S[j]; if(S[j]<0)badmono++;}
        if(S1!=s||S[0]!=1||S[N]!=1)badmono++;
        if(2*S1d!=(ll)N*s+as-a)bad1++;
        vector<int> c=negcf(a,s); ll sm=0;for(size_t i=1;i<c.size();i++)sm+=c[i]-1; if(sm!=N)badN1++;
        vector<int> r=rcf(s%a==0?a:a,s); // s/a=[b1;b2,...] equals a/s=[0;b1,b2..]
        ll sp=0;for(int x:r)sp+=x; if(sp-1!=N)badN2++;
        // integer matrix lower-right entry
        ll mA=1,mB=0,mC=0,mD=1;for(int k:c){ll nA=mA*k+mB,nC=mC*k+mD;mB=-mA;mD=-mC;mA=nA;mC=nC;}
        if(!(mA==a+s&&mC==s&&mD==as-s&&mA*mD-mB*mC==1))badD++;
        if(s<400){Po S2=Sdirect(a,s); if(S2!=S)baddir++;}
        Jt d=jets(a,s);{ // compare jets with exact
          for(int m=0;m<5;m++){I t=0;for(int j=0;j<=N;j++)t+=(I)S[j]*Cb[j][m]; if(t!=d[m])badjet++;}}
        {array<u,2> h=hsh(a,s);for(int e=0;e<2;e++){u t=0;for(int j=N;j>=0;j--)t=add(mul(t,X[e]),(u)S[j]); if(t!=h[e])badhash++;}}
        int m=(s-as)%s; if(a<=m){K.push_back(a);H[S].push_back(a);G[((as-a)%s+s)%s].push_back(a);NS[{N,as-a}].push_back(a);} }
      for(auto&g:G){ll z=g.second.size();allowed+=z*(z-1)/2;} for(auto&g:NS){ll z=g.second.size();eqNsig+=z*(z-1)/2;}
      for(auto&h:H)if(h.second.size()>1){ll z=h.second.size();eqcnt+=z*(z-1)/2; printf("%d",s);for(int a:h.second)printf(" %d",a);puts("");}
    }
    fprintf(stderr,"exact s in [%d,%d): fractions %lld | bad 2S'(1)=Ns+a*-a: %lld | bad N=sum(c_i-1): %lld | bad N=sum pq(s/a)-1: %lld | bad int matrix (a+s,s,a*-s,det1): %lld | bad S(0)=1,monic,S(1)=s,coef>=0: %lld | blocks vs direct (s<400): %lld | jets vs exact: %lld | hash vs exact: %lld\n",A,B,nf,bad1,badN1,badN2,badD,badmono,baddir,badjet,badhash);
    fprintf(stderr,"  reps: allowed pairs %lld ; same (N,a*-a) %lld ; same S (exact) %lld\n",allowed,eqNsig,eqcnt);
    return 0;}
  // scan
  ll allowed=0,sN=0,sS1=0,sNS1=0,s2=0,s3=0,s4=0,eqh=0,eqout=0,cen1=0,cen12=0,cen12diff=0; int first12=-1,firstNS2=-1;
  for(int s=A;s<B;s++){ struct R{int a,N,as;array<u,2>h;};vector<R>K;
    for(int a=1;a<s;a++){ if(__gcd(a,s)!=1)continue; int as=inv(a,s); int m=(s-as)%s; if(a>m)continue;
      vector<int> r=rcf(a,s);int N=-1;for(int x:r)N+=x; K.push_back({a,N,as,hsh(a,s)});}
    map<int,vector<int>> G; for(int i=0;i<(int)K.size();i++)G[((K[i].as-K[i].a)%s+s)%s].push_back(i);
    map<pair<int,int>,vector<int>> NS; map<int,vector<int>> Nn; map<int,vector<int>> Sg;
    for(int i=0;i<(int)K.size();i++){NS[{K[i].N,K[i].as-K[i].a}].push_back(i);}
    for(auto&g:G){ll z=g.second.size();allowed+=z*(z-1)/2;
      map<int,int> cN,cS;for(int i:g.second){cN[K[i].N]++;cS[K[i].as-K[i].a]++;} for(auto&x:cN)sN+=(ll)x.second*(x.second-1)/2; for(auto&x:cS)sS1+=(ll)x.second*(x.second-1)/2;
      if(full){ vector<Jt> J; for(int i:g.second)J.push_back(jets(K[i].a,s));
        for(size_t x=0;x<g.second.size();x++)for(size_t y=0;y<x;y++){ if(J[x][1]==J[y][1]){cen1++; if(J[x][2]==J[y][2]){cen12++; if(K[g.second[x]].h!=K[g.second[y]].h){cen12diff++; if(first12<0){first12=s;fprintf(stderr,"first census S',S'' equal, S differ: s=%d (%d,%d) N=%d,%d sig1=%d,%d\n",s,K[g.second[x]].a,K[g.second[y]].a,K[g.second[x]].N,K[g.second[y]].N,K[g.second[x]].as-K[g.second[x]].a,K[g.second[y]].as-K[g.second[y]].a);}}}}}}}
    map<array<u,2>,vector<int>> H; for(int i=0;i<(int)K.size();i++)H[K[i].h].push_back(i);
    for(auto&h:H)if(h.second.size()>1){ll z=h.second.size();eqh+=z*(z-1)/2; printf("%d",s);for(int i:h.second)printf(" %d",K[i].a);puts("");
       for(int i:h.second)for(int j:h.second)if(i<j&&(K[i].N!=K[j].N||K[i].as-K[i].a!=K[j].as-K[j].a))eqout++;}
    for(auto&g:NS){ll z=g.second.size(); if(z<2)continue; sNS1+=z*(z-1)/2; vector<array<I,5>> sg; for(int i:g.second)sg.push_back(sigmas(jets(K[i].a,s),K[i].N));
      for(size_t x=0;x<g.second.size();x++)for(size_t y=0;y<x;y++){ auto&p=sg[x],&q=sg[y]; if(p[0]!=s||q[0]!=s||p[1]!=K[g.second[x]].as-K[g.second[x]].a)eqout+=1000000;
        if(p[2]==q[2]){s2++; bool hd=K[g.second[x]].h!=K[g.second[y]].h;
          if(hd&&firstNS2<0){firstNS2=s;fprintf(stderr,"first (N,s1,s2) equal, S differ: s=%d (%d,%d) N=%d sig1=%d sig3=%s,%s\n",s,K[g.second[x]].a,K[g.second[y]].a,K[g.second[x]].N,K[g.second[x]].as-K[g.second[x]].a,i2s(p[3]).c_str(),i2s(q[3]).c_str());}
          if(p[3]==q[3]){s3++; if(hd)fprintf(stderr,"SIG123 equal, S differ: s=%d a=%d b=%d N=%d sig4=%s,%s\n",s,K[g.second[x]].a,K[g.second[y]].a,K[g.second[x]].N,i2s(p[4]).c_str(),i2s(q[4]).c_str());
            if(p[4]==q[4])s4++;}}}}
  }
  fprintf(stderr,"scan [%d,%d): allowed %lld | same N %lld | same sig1 %lld | same (N,sig1) %lld | excluded by exact rule %lld | +sig2 %lld | +sig3 %lld | +sig4 %lld | same hash %lld | hash-equal pairs violating (N,sig1) [must be 0]: %lld\n",A,B,allowed,sN,sS1,sNS1,allowed-sNS1,s2,s3,s4,eqh,eqout);
  if(full)fprintf(stderr,"  census-style: same S'(1) %lld, same S'(1),S''(1)/2 %lld, of which S differ %lld\n",cen1,cen12,cen12diff);
}
