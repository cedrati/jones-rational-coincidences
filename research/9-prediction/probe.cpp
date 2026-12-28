// Intrinsic probe (does NOT read the census): enumerate x=(a,beta;c,delta) in SL2(Z), c=b*m<=C0, a mod c,
// with t=n/b (gcd(n,b)=1) such that H=T^t x T^-t is integral, compute the world key (b,n,kappa) exactly as kappa.py
// (Jones rep mod 2^61-1), and print the elements whose key is in the list of target worlds (stdin: lines 'b n kappa').
// usage: ./probe C0 < targets.txt > probe_C0.txt     output: b n kappa c a nraw   (nraw = n of t used)
#include <bits/stdc++.h>
using namespace std;typedef long long ll;typedef unsigned long long ull;typedef __int128 L;
const ull P=(1ULL<<61)-1;const ull U=1234567890123457ULL;
ull mm(ull a,ull b){unsigned __int128 r=(unsigned __int128)a*b;ull lo=(ull)(r&P),hi=(ull)(r>>61);ull s=lo+hi;if(s>=P)s-=P;return s;}
ull pw(ull a,ull e){ull r=1;while(e){if(e&1)r=mm(r,a);a=mm(a,a);e>>=1;}return r;}
ull md(L a){L r=a%(L)P;if(r<0)r+=P;return (ull)r;}
ull UI,DE,DI;
ll fdiv(ll a,ll b){ll q=a/b;if((a%b!=0)&&((a<0)!=(b<0)))q--;return q;}
struct R3{ull a0,a1,a2;};
R3 al(ll a,ll b,ll c,ll d){vector<ll>w;while(c){ll k=fdiv(a,c);w.push_back(k);ll na=a-k*c,nb=b-k*d;a=c;b=d;c=-na;d=-nb;}
 ll s=a;ll last=a*b;ull x0=1,x1=0,x2=0,x3=1;
 auto T=[&](ll k){ll e=k%(ll)(P-1);if(e<0)e+=P-1;ull p=pw(U,e),q=pw(UI,e);ull m=mm((p+P-q)%P,DI);
  ull y0=mm(x0,p),y1=(mm(x0,m)+mm(x1,q))%P,y2=mm(x2,p),y3=(mm(x2,m)+mm(x3,q))%P;x0=y0;x1=y1;x2=y2;x3=y3;};
 for(ll k:w){T(k);ull y0=x1,y1=(P-x0)%P,y2=x3,y3=(P-x2)%P;x0=y0;x1=y1;x2=y2;x3=y3;}
 T(last);
 ull r0=(mm(mm(DE,DE),x1)+mm(DE,(x3+P-x0)%P)+P-x2)%P,r1=(x0+mm(x2,DI))%P,r2=(x3+P-mm(x2,DI))%P;
 if(s<0){r0=(P-r0)%P;r1=(P-r1)%P;r2=(P-r2)%P;}return {r0,r1,r2};}
int main(int argc,char**argv){UI=pw(U,P-2);DE=(U+P-UI)%P;DI=pw(DE,P-2);ll C0=atoll(argv[1]);
 set<tuple<ll,ll,ull>>tg;set<ll>bs;ll B,N;ull K;while(cin>>B>>N>>K){tg.insert({B,N,K});bs.insert(B);}
 ull U2=mm(U,U);long cnt=0;
 for(ll b:bs){for(ll c=b;c<=C0;c+=b){ll m=c/b;for(ll a=1;a<c;a++){if(__gcd(a,c)!=1)continue;
   // delta = a^-1 mod c
   ll x,y;{ll r0=a,r1=c,s0=1,s1=0;while(r1){ll q=r0/r1;ll t=r0-q*r1;r0=r1;r1=t;t=s0-q*s1;s0=s1;s1=t;}x=((s0%c)+c)%c;}
   ll del=x;ll beta=(ll)(((L)a*del-1)/c);
   for(ll n=1;n<b;n++){if(__gcd(n,b)!=1)continue;
     if((((del-a-n*m)%b)+b)%b)continue;
     L num=(L)n*(del-a)-(L)n*n*m; if(num%b)continue;
     ll h0=a+n*m,h3=del-n*m;ll h1=beta+(ll)(num/b);
     // key
     R3 A=al(a,beta,c,del),Bq=al(h0,h1,c,h3);if(A.a1!=Bq.a1||A.a2!=Bq.a2||A.a0==0)continue;
     ull k=mm(Bq.a0,pw(A.a0,P-2));ll nn=n%b,n2=(b-nn)%b;if(n2<nn){nn=n2;k=mm(pw(k,P-2),U2);}
     if(tg.count({b,nn,k})){printf("%lld %lld %llu %lld %lld %lld\n",b,nn,k,c,a,n);cnt++;}
   }}}}
 fprintf(stderr,"found %ld\n",cnt);}
