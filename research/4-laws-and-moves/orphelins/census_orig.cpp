// For each s, all classes of a mod s with the same S_{a/s}(q). Hash: S at two random points mod 2^61-1. Exact S(1),S'(1),S''(1),S'''(1) (jets, int64/128).
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef __int128 I; typedef unsigned __int128 U;
const u P=(1ull<<61)-1; u mul(u a,u b){U t=(U)a*b;u r=(u)(t&P)+(u)(t>>61);return r>=P?r-P:r;} u sub(u a,u b){return a>=b?a-b:a+P-b;}
struct J{I c[4];}; // Taylor at q=1+h
int main(int n,char**v){int A=atoi(v[1]),N=atoi(v[2]);u pt[2]={1234567890123456789ull%P,987654321987654321ull%P};
 vector<array<u,2>>pw(N+3),qi(N+3);for(int e=0;e<2;e++){pw[0][e]=1;qi[0][e]=0;for(int i=1;i<N+3;i++){pw[i][e]=mul(pw[i-1][e],pt[e]);u t=qi[i-1][e]+pw[i-1][e];qi[i][e]=t>=P?t-P:t;}}
 auto C=[](I n,int k)->I{I r=1;for(int i=0;i<k;i++)r=r*(n-i)/(i+1);return r;};
 long long allowed=0,e1=0,e12=0,e123=0,eq=0;
 for(int s=A;s<N;s++){vector<int>id;struct R{array<u,2>h;I d[4];int a,inv;};vector<R>L;
  for(int a=1;a<s;a++)if(__gcd(a,s)==1){
   int r=a,t=s;vector<int>c;while(t){int k=(r+t-1)/t;c.push_back(k);int z=k*t-r;r=t;t=z;}
   R x;x.a=a;u Rn[2]={1,1},Sn[2]={0,0};I Rj[4]={1,0,0,0},Sj[4]={0,0,0,0};
   for(int i=(int)c.size()-1;i>=0;i--){int k=c[i];
     for(int e=0;e<2;e++){u z=sub(mul(qi[k][e],Rn[e]),mul(pw[k-1][e],Sn[e]));Sn[e]=Rn[e];Rn[e]=z;}
     I z[4];for(int m=0;m<4;m++){z[m]=0;for(int j=0;j<=m;j++)z[m]+=C(k,j+1)*Rj[m-j]-C(k-1,j)*Sj[m-j];}
     for(int m=0;m<4;m++){Sj[m]=Rj[m];Rj[m]=z[m];}}
   x.h={Sn[0],Sn[1]};for(int m=0;m<4;m++)x.d[m]=Sj[m];assert(Sj[0]==s);L.push_back(x);}
  // representatives modulo ab=-1
  vector<int>inv(s,0);for(auto&x:L)if(!inv[x.a]){long long g=1;// inverse by ext euclid
     long long o=x.a,m=s,x0=1,x1=0;while(m){long long q=o/m;tie(o,m)=make_pair(m,o-q*m);tie(x0,x1)=make_pair(x1,x0-q*x1);}int b=((x0%s)+s)%s;inv[x.a]=b;inv[b]=x.a;}
  vector<R>K;for(auto&x:L){int m=(s-inv[x.a])%s;if(x.a<=m)K.push_back(x);}
  // group by  a^-1 - a  mod s
  map<int,vector<int>>G;for(int i=0;i<(int)K.size();i++)G[((inv[K[i].a]-K[i].a)%s+s)%s].push_back(i);
  map<array<u,2>,vector<int>>H;for(auto&x:K)H[x.h].push_back(x.a);
  for(auto&g:G)for(size_t i=0;i<g.second.size();i++)for(size_t j=0;j<i;j++){auto&x=K[g.second[i]],&y=K[g.second[j]];allowed++;
    bool q1=x.d[1]==y.d[1],q2=q1&&x.d[2]==y.d[2],q3=q2&&x.d[3]==y.d[3];e1+=q1;e12+=q2;e123+=q3;eq+=x.h==y.h;}
  for(auto&h:H)if(h.second.size()>1){printf("%d",s);for(int a:h.second)printf(" %d",a);puts("");}
 }
 fprintf(stderr,"s in [%d,%d): allowed %lld ; same S' %lld ; same S',S'' %lld ; same S',S'',S''' %lld ; same S %lld\n",A,N,allowed,e1,e12,e123,eq);}
