// For s in [A,B): fractions a/s, invariants N=deg S, sigma_k = sum c_j (2j-N)^k (k=1..K), exact (int128),
// plus hash of S at 2 points mod 2^61-1. Pairs a,b in the same class of a^-1-a mod s (one rep per {a,-1/a}), a!=b.
// stderr: counts. stdout: lines "TYPE s a b ..." for pairs agreeing on N,sigma1..sigma3 (or sigma1,2 & S' etc) but S differs.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef __int128 I; typedef unsigned __int128 U;
const u P=(1ull<<61)-1; u mul(u a,u b){U t=(U)a*b;u r=(u)(t&P)+(u)(t>>61);return r>=P?r-P:r;} u sub(u a,u b){return a>=b?a-b:a+P-b;}
const int K=7; // jets 0..K-1
string str(I x){if(x==0)return "0";bool n=x<0;if(n)x=-x;string s;while(x){s+=char('0'+(int)(x%10));x/=10;}if(n)s+='-';reverse(s.begin(),s.end());return s;}
int main(int argc,char**v){int A=atoi(v[1]),B=atoi(v[2]);u pt[2]={1234567890123456789ull%P,987654321987654321ull%P};
 int NN=B+3; vector<array<u,2>>pw(NN),qi(NN);for(int e=0;e<2;e++){pw[0][e]=1;qi[0][e]=0;for(int i=1;i<NN;i++){pw[i][e]=mul(pw[i-1][e],pt[e]);u t=qi[i-1][e]+pw[i-1][e];qi[i][e]=t>=P?t-P:t;}}
 auto C=[](I n,int k)->I{if(k<0||n<k) return 0; I r=1;for(int i=0;i<k;i++)r=r*(n-i)/(i+1);return r;};
 I st[K][K]={};st[0][0]=1;for(int n=1;n<K;n++)for(int k=1;k<=n;k++)st[n][k]=st[n-1][k-1]+k*st[n-1][k];
 I fact[K];fact[0]=1;for(int i=1;i<K;i++)fact[i]=fact[i-1]*i;
 long long cnt[20]={0};
 for(int s=max(A,3);s<B;s++){
  struct R{array<u,2>h;I sig[K];I d1,d2,d3;int N,a,inv;};vector<R>L;vector<int>inv(s,0);
  for(int a=1;a<s;a++)if(__gcd(a,s)==1){
   long long o=a,m=s,x0=1,x1=0;while(m){long long q=o/m;tie(o,m)=make_pair(m,o-q*m);tie(x0,x1)=make_pair(x1,x0-q*x1);}inv[a]=((x0%s)+s)%s;}
  for(int a=1;a<s;a++)if(__gcd(a,s)==1){
   int r=a+s,t=s;vector<int>c;while(t){int k=(r+t-1)/t;c.push_back(k);int z=k*t-r;r=t;t=z;}
   R x;x.a=a;x.inv=inv[a];u Rn[2]={1,1},Sn[2]={0,0};I Rj[K]={1},Sj[K]={0};for(int i=1;i<K;i++){Rj[i]=0;Sj[i]=0;}
   int N=0;for(size_t i=1;i<c.size();i++)N+=c[i]-1;x.N=N;
   for(int i=(int)c.size()-1;i>=0;i--){int k=c[i];
     for(int e=0;e<2;e++){u z=sub(mul(qi[k][e],Rn[e]),mul(pw[k-1][e],Sn[e]));Sn[e]=Rn[e];Rn[e]=z;}
     I z[K];for(int mm=0;mm<K;mm++){z[mm]=0;for(int j=0;j<=mm;j++)z[mm]+=C(k,j+1)*Rj[mm-j]-C(k-1,j)*Sj[mm-j];}
     for(int mm=0;mm<K;mm++){Sj[mm]=Rj[mm];Rj[mm]=z[mm];}}
   if(Sj[0]!=s){fprintf(stderr,"bad\n");return 1;}
   x.h={Sn[0],Sn[1]}; x.d1=Sj[1];x.d2=Sj[2];x.d3=Sj[3];
   I M[K];for(int i=0;i<K;i++){M[i]=0;for(int mm=0;mm<=i;mm++)M[i]+=st[i][mm]*fact[mm]*Sj[mm];}
   for(int k=0;k<K;k++){I t2=0,p2=1;for(int i=0;i<=k;i++){I pn=1;for(int j=0;j<k-i;j++)pn*=-N;t2+=C(k,i)*p2*pn*M[i];p2*=2;}x.sig[k]=t2;}
   if(x.sig[1]!=(I)(inv[a]-a)){fprintf(stderr,"sigma1 formula fails s=%d a=%d\n",s,a);return 1;}
   L.push_back(x);}
  vector<int>idx(s,-1);for(int i=0;i<(int)L.size();i++)idx[L[i].a]=i;
  vector<int>K2;for(auto&x:L){int mm=(s-x.inv)%s;if(x.a<=mm)K2.push_back(idx[x.a]);}
  map<int,vector<int>>G;for(int i:K2)G[((L[i].inv-L[i].a)%s+s)%s].push_back(i);
  for(auto&g:G)for(size_t i=0;i<g.second.size();i++)for(size_t j=0;j<i;j++){R&x=L[g.second[i]],&y=L[g.second[j]];
    bool eqS=x.h==y.h, eN=x.N==y.N, e1=x.sig[1]==y.sig[1], eD=x.d1==y.d1, e2=x.sig[2]==y.sig[2], e3=x.sig[3]==y.sig[3],e4=x.sig[4]==y.sig[4],e5=x.sig[5]==y.sig[5],e6=x.sig[6]==y.sig[6];
    cnt[0]++; cnt[1]+=eN; cnt[2]+=e1; cnt[3]+=eN&&e1; cnt[4]+=eD; cnt[5]+=eN&&e1&&e2; cnt[6]+=eN&&e1&&e2&&e3; cnt[7]+=eN&&e1&&e2&&e3&&e4;
    cnt[8]+=eN&&e1&&e2&&e3&&e4&&e5; cnt[9]+=eN&&e1&&e2&&e3&&e4&&e5&&e6; cnt[10]+=eqS; cnt[11]+=e1&&e2; cnt[12]+=eD&&!(eN&&e1);
    if(eqS&&!(eN&&e1&&e2&&e3&&e4&&e5&&e6)){fprintf(stderr,"ERROR equal S but invariants differ s=%d %d %d\n",s,x.a,y.a);}
    if(x.d1==y.d1&&x.d2==y.d2&&!eqS) printf("CENS%d s=%d a=%d b=%d N=%d,%d sig1=%s,%s\n",x.d3==y.d3?3:2,s,x.a,y.a,x.N,y.N,str(x.sig[1]).c_str(),str(y.sig[1]).c_str());
    bool tri=eN&&e1&&e2;
    if(tri&&!eqS){int lvl=2;if(e3){lvl=3;if(e4){lvl=4;if(e5){lvl=5;if(e6)lvl=6;}}}
      printf("AGREE%d s=%d a=%d b=%d N=%d sig1=%s ai=%d bi=%d\n",lvl,s,x.a,y.a,x.N,str(x.sig[1]).c_str(),x.inv,y.inv);}
  }}
 const char*nm[]={"allowed pairs","same N","same sigma1","same N&sigma1","same S'(1)","same N,s1,s2","+s3","+s4","+s5","+s6","same S","same s1&s2 (no N)","same S'(1) but (N,s1) differ"};
 fprintf(stderr,"s in [%d,%d):",A,B);for(int i=0;i<13;i++)fprintf(stderr," | %s %lld",nm[i],cnt[i]);fprintf(stderr,"\n");}
