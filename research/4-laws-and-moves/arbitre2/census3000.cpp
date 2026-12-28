// arbitre2: SS (S-hash, up to reversal) and JJ (exact Kauffman bracket of 2-bridge knots, up to unit and mirror) orbit-pair counts, s<SMAX.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 u128; typedef long long ll;
static const u64 P=(1ULL<<61)-1;
static inline u64 mulm(u64 a,u64 b){u128 r=(u128)a*b; u64 lo=(u64)(r&P),hi=(u64)(r>>61),s=lo+hi; if(s>=P)s-=P; return s;}
static inline u64 addm(u64 a,u64 b){u64 s=a+b; if(s>=P)s-=P; return s;}
static inline u64 negm(u64 a){return a?P-a:0;}
static u64 powm(u64 a,u64 e){u64 r=1;while(e){if(e&1)r=mulm(r,a);a=mulm(a,a);e>>=1;}return r;}
struct Ev{u64 x; vector<u64> pw,qi; void build(long n){pw.assign(n+3,1);qi.assign(n+3,0);for(long k=1;k<n+3;k++){pw[k]=mulm(pw[k-1],x);qi[k]=addm(qi[k-1],pw[k-1]);}}
 void dig(u64&c,u64&d,long k){u64 nc=addm(mulm(c,qi[k]),d),nd=negm(mulm(c,pw[k-1]));c=nc;d=nd;}
 void two(u64&c,u64&d,long k){if(!k)return;u64 nc=addm(mulm(c,qi[k+1]),mulm(d,qi[k])),nd=negm(addm(mulm(c,mulm(x,qi[k])),mulm(d,mulm(x,qi[k-1]))));c=nc;d=nd;}
 u64 S(const vector<long>&A){u64 c=0,d=1;dig(c,d,2);int r=A.size();for(int i=0;i<r;i++){if(i%2==0)two(c,d,A[i]-1);else dig(c,d,(i<r-1)?A[i]+2:A[i]+1);}return c;}};
static long inv(long a,long m){long r0=a%m,r1=m,s0=1,s1=0;while(r1){long q=r0/r1,t=r0-q*r1;r0=r1;r1=t;t=s0-q*s1;s0=s1;s1=t;}s0%=m;if(s0<0)s0+=m;return s0;}
static void rcf(long n,long d,vector<long>&A){A.clear();while(d){A.push_back(n/d);long r=n%d;n=d;d=r;}}
// exact bracket: Laurent arrays
typedef vector<ll> LP; // index i <-> exponent i-OFF
static vector<ll> bracket(long p,long q){
  vector<long> A; rcf(p,q,A); long c=0; for(long x:A)c+=x; long OFF=3*c+8, W=2*OFF+1;
  LP f0(W,0),fi(W,0); int k=A.size()-1;
  // sequence i=k..0 ; type of i: H if (k-i) even else V; if k odd flip so that i=0 is H
  auto typ=[&](int i){bool H=((k-i)%2==0); if(k%2==1)H=!H; return H;};
  if(typ(k)) f0[OFF]=1; else fi[OFF]=1;
  LP n0(W),ni(W);
  for(int i=k;i>=0;i--){ bool H=typ(i);
    for(long r=0;r<A[i];r++){ fill(n0.begin(),n0.end(),0); fill(ni.begin(),ni.end(),0);
      for(long e=3;e<W-3;e++){ ll a=f0[e],b=fi[e]; if(!a&&!b) continue;
        if(H){ n0[e-1]+=a; ni[e+1]+=a; ni[e+3]-=b; }        // f0'=A^-1 f0 ; fi'=A f0 - A^3 fi
        else { n0[e-3]-=a; n0[e-1]+=b; ni[e+1]+=b; } }      // f0'=-A^-3 f0 + A^-1 fi ; fi'=A fi
      swap(f0,n0); swap(fi,ni); } }
  LP br(W,0); for(long e=2;e<W-2;e++){ br[e]+=fi[e]; br[e+2]-=f0[e]; br[e-2]-=f0[e]; } // f0*d + fi, d=-A^2-A^-2
  // to u: <K>=A^k sum c_j A^{4j} ; J(u) ~ sum c_j (-1)^j u^{-2j} -> coefficient list in u^2 (reversed order of j)
  long lo=-1,hi=-1; for(long e=0;e<W;e++) if(br[e]){ if(lo<0)lo=e; hi=e; }
  vector<ll> cj; for(long e=lo;e<=hi;e+=4){ ll v=br[e]; long j=(e-lo)/4; cj.push_back((j%2)?-v:v);} 
  for(long e=lo;e<=hi;e++) if(br[e] && (e-lo)%4) { fprintf(stderr,"bad exponents p=%ld q=%ld\n",p,q); exit(1);}
  reverse(cj.begin(),cj.end()); // ascending powers of u^2
  ll sum=0; for(ll v:cj) sum+=v; if(sum<0) for(ll&v:cj) v=-v;
  return cj;
}
int main(int argc,char**argv){ long SMAX=atol(argv[1]);
  mt19937_64 rng(777); Ev E1,E2,F1,F2; E1.x=rng()%P; E2.x=rng()%P; F1.x=powm(E1.x,P-2); F2.x=powm(E2.x,P-2);
  long SS=0, JJodd=0, JJeven=0, Sorb=0; vector<long> A; long jfails=0;
  FILE* fo=fopen("jj3000.txt","w");
  for(long s=2;s<SMAX;s++){
    E1.build(s);E2.build(s);F1.build(s);F2.build(s);
    map<array<u64,4>,vector<long>> GS; map<vector<ll>,vector<long>> GJ;
    for(long a=1;a<s;a++){ if(std::gcd(a,s)!=1) continue; long ai=inv(a,s);
      long r=min(min(a,s-a),min(ai,s-ai)); if(r!=a) continue; Sorb++;
      rcf(s,a,A); long N=-1; for(long x:A) N+=x;
      u64 h1=E1.S(A),h2=E2.S(A); u64 g1=mulm(F1.S(A),E1.pw[N]), g2=mulm(F2.S(A),E2.pw[N]); // reversed: x^N S(1/x)
      array<u64,4> k1={h1,h2,0,0},k2={g1,g2,0,0}; array<u64,4> key = (make_pair(h1,h2)<make_pair(g1,g2))?array<u64,4>{h1,h2,g1,g2}:array<u64,4>{g1,g2,h1,h2};
      GS[key].push_back(a);
      if(s>=3){ vector<ll> J=bracket(s,a); vector<ll> R(J.rbegin(),J.rend()); vector<ll> key2=min(J,R); GJ[key2].push_back(a);} }
    for(auto&kv:GS){ long n=kv.second.size(); SS+=n*(n-1)/2; }
    for(auto&kv:GJ){ long n=kv.second.size(); if(s%2) JJodd+=n*(n-1)/2; else JJeven+=n*(n-1)/2;
       if(s%2 && n>1){ fprintf(fo,"%ld",s); for(long x:kv.second) fprintf(fo," %ld",x); fprintf(fo,"\n"); } }
  }
  fclose(fo);
  printf("s<%ld: V-orbits=%ld  SS orbit pairs=%ld  JJ orbit pairs (odd s)=%ld  JJ (even s)=%ld\n",SMAX,Sorb,SS,JJodd,JJeven);
}
