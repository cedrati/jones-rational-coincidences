// arbitre2: independent census of S-coincidences for s = L*q (q prime), by hashing S at 2 random points mod 2^61-1.
// For every representative a (a <= -a^{-1} mod s) computes S_{a/s}(x1), S_{a/s}(x2) (regular CF -> negative CF conversion),
// groups ALL reps by hash (no invariant used for grouping), and checks that hash-equal reps share (N, a*-a).
// Different hash => different polynomials (ring morphism Z[x] -> F_P). Output totals per class.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef unsigned __int128 u128;
static const u64 P=(1ULL<<61)-1;
static inline u64 mulm(u64 a,u64 b){u128 r=(u128)a*b; u64 lo=(u64)(r&P), hi=(u64)(r>>61); u64 s=lo+hi; if(s>=P)s-=P; return s;}
static inline u64 addm(u64 a,u64 b){u64 s=a+b; if(s>=P)s-=P; return s;}
static inline u64 negm(u64 a){return a?P-a:0;}
struct H{ vector<u64> pw, qi; u64 x;
  void build(u64 x0,long n){x=x0; pw.assign(n+3,0); qi.assign(n+3,0); pw[0]=1; for(long k=1;k<n+3;k++) pw[k]=mulm(pw[k-1],x); qi[0]=0; for(long k=1;k<n+3;k++) qi[k]=addm(qi[k-1],pw[k-1]);}
  // matrices as (a,b,c,d); we only need the bottom row of the running product: (c,d)
  inline void dig(u64&c,u64&d,long k){ // times [[ [k], -x^{k-1} ],[1,0]]
    u64 nc=addm(mulm(c,qi[k]),d); u64 nd=negm(mulm(c,pw[k-1])); c=nc; d=nd; }
  inline void two(u64&c,u64&d,long k){ // times M(2)^k = [[ [k+1], -x[k] ],[ [k], -x[k-1] ]]
    if(k==0) return; u64 nc=addm(mulm(c,qi[k+1]),mulm(d,qi[k])); u64 nd=negm(addm(mulm(c,mulm(x,qi[k])),mulm(d,mulm(x,qi[k-1])))); c=nc; d=nd; }
  u64 S(const vector<long>&A){ // A = partial quotients of s/a
    u64 c=0,d=1; dig(c,d,2); int r=A.size();
    for(int i=0;i<r;i++){ if(i%2==0) two(c,d,A[i]-1); else dig(c,d,(i<r-1)?A[i]+2:A[i]+1); }
    return c; }
};
static long inv(long a,long m){ long r0=a%m,r1=m,s0=1,s1=0; while(r1){long q=r0/r1,t=r0-q*r1;r0=r1;r1=t;t=s0-q*s1;s0=s1;s1=t;} s0%=m; if(s0<0)s0+=m; return s0;}
static bool isprime(long n){ if(n<2) return false; for(long d=2;d*d<=n;d++) if(n%d==0) return false; return true;}
int main(int argc,char**argv){
  long L=atol(argv[1]),Qmin=atol(argv[2]),Qmax=atol(argv[3]); int verbose=argc>4?atoi(argv[4]):0;
  mt19937_64 rng(0xA5B1C2D3E4F5ULL^ (u64)L); 
  u64 x1=rng()%P, x2=rng()%P;
  H h1,h2; long nprimes=0, badeq=0, goodeq=0, inconsistent=0, sgood=0, sgoodwith=0, cntq4000=0;
  vector<long> A; 
  for(long q=Qmin;q<Qmax;q++){
    if(!isprime(q)||q==L) continue; if(L%q==0) continue;
    long s=L*q; nprimes++; long L2=L*L; bool good=(q%L2==1)||(q%L2==L2-1);
    h1.build(x1,s); h2.build(x2,s);
    struct R{u64 a,b; long N,D,x;}; vector<R> v; v.reserve(s/2+2);
    for(long a=1;a<s;a++){ if(std::gcd(a,s)!=1) continue; long ai=inv(a,s); long neg=s-ai; if(a>neg) continue;
      A.clear(); long n=s,d=a; while(d){A.push_back(n/d); long r=n%d; n=d; d=r;}
      long N=-1; for(long t:A) N+=t;
      v.push_back({h1.S(A),h2.S(A),N,ai-a,a}); }
    sort(v.begin(),v.end(),[](const R&x,const R&y){return x.a<y.a||(x.a==y.a&&x.b<y.b);});
    long eqpairs=0;
    for(size_t i=0;i<v.size();){ size_t j=i; while(j<v.size()&&v[j].a==v[i].a&&v[j].b==v[i].b) j++;
      for(size_t k=i;k<j;k++) for(size_t l=k+1;l<j;l++){ eqpairs++; if(v[k].N!=v[l].N||v[k].D!=v[l].D) inconsistent++;
          if(verbose||!good) printf("EQ s=%ld q=%ld qmodL2=%ld a=%ld b=%ld N=%ld,%ld D=%ld,%ld\n",s,q,q%L2,v[k].x,v[l].x,v[k].N,v[l].N,v[k].D,v[l].D);}
      i=j; }
    if(good){ goodeq+=eqpairs; sgood++; if(eqpairs) sgoodwith++; else printf("GOOD CLASS WITHOUT COINCIDENCE: s=%ld q=%ld\n",s,q);} else badeq+=eqpairs;
    if(q<4000) cntq4000+=eqpairs;
  }
  printf("L=%ld q in [%ld,%ld): primes=%ld | hash-equal rep pairs: bad classes=%ld, good classes=%ld | good-class s: %ld, with coincidence: %ld | hash-equal pairs violating (N,a*-a) equality: %ld | pairs with q<4000: %ld\n",
     L,Qmin,Qmax,nprimes,badeq,goodeq,sgood,sgoodwith,inconsistent,cntq4000);
}
