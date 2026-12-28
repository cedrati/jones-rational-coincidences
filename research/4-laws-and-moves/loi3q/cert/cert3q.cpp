// Certified search for s=L*q: pairs of distinct reps (a, b) (one rep per {a,-1/a}) with equal (N, a*-a)
// [both PROVEN necessary for S_a=S_b]; then rigorous separation by S(x0) mod P (different value => different S).
// Also stats: sigma2 (exact, int128) and S mod Phi_3^3 (coeffs mod P).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef __int128 i128; typedef unsigned __int128 u128;
const u64 P=(1ULL<<61)-1;
u64 mulm(u64 a,u64 b){u128 r=(u128)a*b; u64 lo=(u64)(r&P), hi=(u64)(r>>61); u64 s=lo+hi; if(s>=P)s-=P; return s;}
u64 addm(u64 a,u64 b){u64 s=a+b; if(s>=P)s-=P; return s;}
u64 subm(u64 a,u64 b){return a>=b?a-b:a+P-b;}
u64 powm(u64 a,u64 e){u64 r=1;while(e){if(e&1)r=mulm(r,a);a=mulm(a,a);e>>=1;}return r;}
struct Ev{ u64 x, ix1; // x, 1/(x-1)
  u64 qint(long k){ return mulm(subm(powm(x,k),1),ix1);} };
// 2x2 matrices mod P
struct M2{u64 a,b,c,d;};
M2 mul(const M2&A,const M2&B){return {addm(mulm(A.a,B.a),mulm(A.b,B.c)),addm(mulm(A.a,B.b),mulm(A.b,B.d)),addm(mulm(A.c,B.a),mulm(A.d,B.c)),addm(mulm(A.c,B.b),mulm(A.d,B.d))};}
// negative cf digit c: ([c], -x^{c-1}; 1, 0); block 2^k: ([k+1], -x[k]; [k], -x[k-1])
M2 dig(Ev&E,long c){return {E.qint(c),subm(0,powm(E.x,c-1)),1,0};}
M2 two(Ev&E,long k){ if(k==0) return {1,0,0,1}; return {E.qint(k+1),subm(0,mulm(E.x,E.qint(k))),E.qint(k),subm(0,mulm(E.x,E.qint(k-1)))};}
// regular cf of a/s in (0,1): partial quotients of s/a
void rcf(long a,long s,vector<long>&out){out.clear(); long n=s,d=a; while(d){out.push_back(n/d); long r=n%d; n=d; d=r;}}
u64 Sval(Ev&E,const vector<long>&A){
  // negative cf of 1+a/s: 2, 2^{a1-1}, a2+2, 2^{a3-1}, ..., last digit a_r+1 if r even
  int r=A.size(); M2 M={addm(1,E.x),subm(0,E.x),1,0};
  for(int i=0;i<r;i++){
    if(i%2==0) M=mul(M,two(E,A[i]-1));
    else M=mul(M,dig(E,(i<r-1)?A[i]+2:A[i]+1));
  }
  return M.c;
}
// exact jets at q=1+h up to h^2, binomial basis: [k] -> (k, C(k,2), C(k,3))
struct J{ i128 v[3]; };
J jm(const J&a,const J&b){J r; r.v[0]=a.v[0]*b.v[0]; r.v[1]=a.v[0]*b.v[1]+a.v[1]*b.v[0]; r.v[2]=a.v[0]*b.v[2]+a.v[1]*b.v[1]+a.v[2]*b.v[0]; return r;}
J ja(const J&a,const J&b){J r; for(int i=0;i<3;i++) r.v[i]=a.v[i]+b.v[i]; return r;}
J jn(const J&a){J r; for(int i=0;i<3;i++) r.v[i]=-a.v[i]; return r;}
J jq(i128 k){ // [k]_q, k>=0
  return {{k, k*(k-1)/2, k*(k-1)*(k-2)/6}};}
J jpow(i128 e){ // q^e = (1+h)^e
  return {{1,e,e*(e-1)/2}};}
struct JM{J a,b,c,d;};
JM jmul(const JM&A,const JM&B){return {ja(jm(A.a,B.a),jm(A.b,B.c)),ja(jm(A.a,B.b),jm(A.b,B.d)),ja(jm(A.c,B.a),jm(A.d,B.c)),ja(jm(A.c,B.b),jm(A.d,B.d))};}
J one(){return {{1,0,0}};} J zero(){return {{0,0,0}};}
JM jdig(i128 c){return {jq(c),jn(jpow(c-1)),one(),zero()};}
JM jtwo(i128 k){ if(k==0) return {one(),zero(),zero(),one()}; return {jq(k+1),jn(jm(jpow(1),jq(k))),jq(k),jn(jm(jpow(1),jq(k-1)))};}
J Sjet(const vector<long>&A){
  int r=A.size(); JM M={ja(one(),jpow(1)),jn(jpow(1)),one(),zero()};
  for(int i=0;i<r;i++){ if(i%2==0) M=jmul(M,jtwo(A[i]-1)); else M=jmul(M,jdig((i<r-1)?A[i]+2:A[i]+1)); }
  return M.c;
}
long inv(long a,long m){ long g=m,x=0,x1=1,aa=a%m; long b=m; long r0=aa,r1=b; long s0=1,s1=0; while(r1){long qq=r0/r1; long t=r0-qq*r1; r0=r1;r1=t; t=s0-qq*s1; s0=s1;s1=t;} long v=s0%m; if(v<0)v+=m; return v;}
bool isprime(long n){ if(n<2)return false; for(long d=2;d*d<=n;d++) if(n%d==0) return false; return true;}
int main(int argc,char**argv){
  long L=atol(argv[1]), Qmin=atol(argv[2]), Qmax=atol(argv[3]); int verbose=argc>4?atoi(argv[4]):0;
  Ev E1{1234567890123ULL,0}, E2{987654321987654ULL,0};
  E1.ix1=powm(subm(E1.x,1),P-2); E2.ix1=powm(subm(E2.x,1),P-2);
  long totq=0, totcand=0, totbadequal=0, sep_s2=0, totgoodeq=0;
  vector<long> A;
  for(long q=Qmin;q<Qmax;q++){
    if(!isprime(q)||q==L||L%q==0) continue;
    long s=L*q; bool good = (q%(L*L)==1)||(q%(L*L)==L*L-1);
    map<pair<long,long>,vector<long>> G;
    for(long a=1;a<s;a++){ if(std::gcd(a,s)!=1) continue; long ai=inv(a,s); long neg=(s-ai)%s; if(a>neg) continue;
      rcf(a,s,A); long N=-1; for(long x:A) N+=x; G[{N,ai-a}].push_back(a);}
    long cand=0, eqc=0, s2sep=0;
    for(auto&kv:G){ auto&V=kv.second; if(V.size()<2) continue;
      vector<u64> h1(V.size()),h2(V.size()); vector<i128> s2(V.size());
      for(size_t i=0;i<V.size();i++){ rcf(V[i],s,A); h1[i]=Sval(E1,A); h2[i]=Sval(E2,A);
        J j=Sjet(A); i128 N=kv.first.first; i128 T1=j.v[1], T2=j.v[2]; // S'(1), S''(1)/2
        s2[i]=4*(2*T2+T1)-4*N*T1+N*N*(i128)s; }
      for(size_t i=0;i<V.size();i++) for(size_t k=i+1;k<V.size();k++){ cand++;
        bool eq=(h1[i]==h1[k]&&h2[i]==h2[k]);
        if(eq){ eqc++; if(verbose||!good) printf("EQUAL-HASH s=%ld q=%ld (q mod %ld=%ld) a=%ld b=%ld\n",s,q,L*L,q%(L*L),V[i],V[k]); }
        else { long d=(long)((s2[i]-s2[k])%27); if(d) s2sep++; else if(!good) printf("  not separated by sigma2 mod 27: s=%ld a=%ld b=%ld\n",s,V[i],V[k]); }
      }
    }
    totq++; totcand+=cand; if(!good) totbadequal+=eqc; else totgoodeq+=eqc;
    if(verbose) printf("q=%ld cand=%ld eq=%ld\n",q,cand,eqc);
  }
  printf("L=%ld q in [%ld,%ld): primes=%ld, (N,sigma1)-candidate pairs=%ld, hash-equal pairs in classes q!=+-1 mod L^2: %ld, in good classes: %ld\n",L,Qmin,Qmax,totq,totcand,totbadequal,totgoodeq);
}
