// census for s=l^e (l prime = 1 mod 4): candidates a with a^2=-1 mod l; hash S at 2 points mod 2^61-1, plus degree and a*-a.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 U; typedef long long ll;
const u64 P=(1ull<<61)-1; u64 mulm(u64 a,u64 b){U t=(U)a*b;u64 r=(u64)(t&P)+(u64)(t>>61);return r>=P?r-P:r;}
u64 addm(u64 a,u64 b){u64 r=a+b;return r>=P?r-P:r;} u64 subm(u64 a,u64 b){return a>=b?a-b:a+P-b;}
u64 pw(u64 b,u64 e){u64 r=1;while(e){if(e&1)r=mulm(r,b);b=mulm(b,b);e>>=1;}return r;}
const u64 PT[2]={1234567890123456789ull%P,987654321987654321ull%P};
u64 IQ1[2];
ll inv(ll a,ll m){ll g=m,x=0,x1=1,aa=a%m; ll b=m; ll u=1,v=0; // ext gcd
 ll r0=aa,r1=m,s0=1,s1=0;while(r1){ll q=r0/r1;tie(r0,r1)=make_pair(r1,r0-q*r1);tie(s0,s1)=make_pair(s1,s0-q*s1);}return ((s0%m)+m)%m;}
struct Res{u64 h[2];ll deg;};
Res Shash(ll a,ll s){ // negative CF of a/s+1 digits, matrices M(c)=[[ [c], -q^{c-1}],[1,0]], product left to right; S = bottom-left? use same as census: backward recursion
 vector<ll>c; ll r=a+s,t=s; while(t){ll k=(r+t-1)/t;c.push_back(k);ll z=k*t-r;r=t;t=z;}
 Res R; ll deg=0; for(ll k:c)deg+=k-1; R.deg=deg; // degree? (checked below against python)
 for(int e=0;e<2;e++){u64 Rn=1,Sn=0;
  for(int i=(int)c.size()-1;i>=0;i--){ll k=c[i];u64 qk1=pw(PT[e],k-1);u64 qk=mulm(qk1,PT[e]);u64 qi=mulm(subm(qk,1),IQ1[e]);
    u64 z=subm(mulm(qi,Rn),mulm(qk1,Sn));Sn=Rn;Rn=z;}
  R.h[e]=Sn;}
 return R;}
int main(int argc,char**argv){ll L0=atoll(argv[1]),L1=atoll(argv[2]);int E=atoi(argv[3]);
 for(int e=0;e<2;e++)IQ1[e]=pw(subm(PT[e],1),P-2);
 for(ll l=L0;l<L1;l++){bool pr=l>1;for(ll d=2;d*d<=l;d++)if(l%d==0){pr=false;break;} if(!pr||l%4!=1)continue;
  ll s=1;for(int i=0;i<E;i++)s*=l;
  ll i0=0;for(ll x=1;x<l;x++)if((x*x+1)%l==0){i0=x;break;}
  map<tuple<u64,u64,ll>,vector<ll>>G; ll ncand=0;
  for(ll a=1;a<s;a++){ll r=a%l;if(r!=i0&&r!=l-i0)continue; // a^2=-1 mod l
    ll m=(s-inv(a,s))%s; if(a>m)continue; // representative of {a,-1/a}
    ncand++; Res R=Shash(a,s); ll ast=inv(a,s); G[{R.h[0],R.h[1],ast-a}].push_back(a);}
  int ncl=0; string out;
  for(auto&g:G)if(g.second.size()>1){ncl++;out+=" [";for(ll a:g.second)out+=to_string(a)+",";out+="]";}
  printf("%lld %d %lld %d%s\n",l,E,ncand,ncl,out.c_str());fflush(stdout);}}
