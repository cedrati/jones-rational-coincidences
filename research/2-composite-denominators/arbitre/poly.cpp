// Independent audit program. Exact integer polynomials S_{a/s}(q), KMRWY Section 2.
// x = a/s + 1 > 1, x = c1 - 1/(c2 - ... ), c_i >= 2 ; (R,S)^T = M(c1)...M(cl) (1,0)^T,
// M(c) = ([c]_q, -q^(c-1); 1, 0).  Computed here by a FORWARD product of 2x2 matrices
// (left to right), not by the backward vector recurrence.
// Modes:
//   eq  N        : for s<N, groups of reps (a <= (s-a^-1) mod s) with identical S; prints "s a1 a2 ..."
//   all N        : for s<N, groups of ALL a in [1,s) with identical S (full classes) "s a1 a2 ..."
//   lemma N      : checks S(1)=s, coefficients >=0, 2S'(1) = a^-1 - a mod s, count fractions
//   primes N     : for primes p<N, number of distinct S_{a/p}, compare to (p+1)/2 or (p-1)/2
//   show a s     : prints coefficients
#include <bits/stdc++.h>
using namespace std;
typedef long long ll; typedef vector<ll> P;
static void trim(P&p){while(!p.empty()&&p.back()==0)p.pop_back();}
static P add(const P&x,const P&y){P r(max(x.size(),y.size()),0);for(size_t i=0;i<x.size();i++)r[i]+=x[i];for(size_t i=0;i<y.size();i++)r[i]+=y[i];trim(r);return r;}
// x * [c]_q  via prefix sums
static P qmul(const P&x,int c){if(x.empty())return P();P r(x.size()+c-1,0);ll acc=0;
  for(size_t j=0;j<r.size();j++){if(j<x.size())acc+=x[j];if(j>=(size_t)c&&j-c<x.size())acc-=x[j-c];r[j]=acc;}trim(r);return r;}
static P shneg(const P&x,int k){if(x.empty())return P();P r(x.size()+k,0);for(size_t i=0;i<x.size();i++)r[i+k]=-x[i];return r;}
vector<int> digits(ll num,ll den){vector<int>c;ll r=num,t=den;while(t){ll k=(r+t-1)/t;if(k<2){fprintf(stderr,"digit<2\n");exit(1);}c.push_back(k);ll z=k*t-r;r=t;t=z;}return c;}
// forward product: [A B; C D] * M(c) = [A[c]+B, -A q^(c-1); C[c]+D, -C q^(c-1)]
P Spoly(int a,int s){vector<int>c=digits((ll)a+s,s);P A{1},B,C,D{1};
  for(int k:c){P nA=add(qmul(A,k),B),nB=shneg(A,k-1),nC=add(qmul(C,k),D),nD=shneg(C,k-1);A=nA;B=nB;C=nC;D=nD;}
  // first column = (A, C)
  return C;}
ll inv(ll a,ll m){ll g=m,x=0,y=1,aa=a%m; // ext euclid
  ll r0=m,r1=aa,s0=0,s1=1;while(r1){ll q=r0/r1;ll t=r0-q*r1;r0=r1;r1=t;t=s0-q*s1;s0=s1;s1=t;}(void)g;(void)x;(void)y;
  if(r0!=1)return -1;return ((s0%m)+m)%m;}
int main(int argc,char**argv){string mode=argv[1];
 if(mode=="show"){int a=atoi(argv[2]),s=atoi(argv[3]);P S=Spoly(a,s);for(ll v:S)printf("%lld ",v);ll d=0;for(size_t i=0;i<S.size();i++)d+=i*S[i];printf("| S'(1)=%lld\n",d);return 0;}
 int N=atoi(argv[2]);
 if(mode=="eq"||mode=="all"){bool reps=mode=="eq";for(int s=2;s<N;s++){map<P,vector<int>>G;
   for(int a=1;a<s;a++)if(__gcd(a,s)==1){ll ia=inv(a,s);ll m=((s-ia)%s+s)%s;if(reps&&!(a<=m))continue;G[Spoly(a,s)].push_back(a);}
   for(auto&g:G)if(g.second.size()>1){printf("%d",s);for(int a:g.second)printf(" %d",a);puts("");}}return 0;}
 if(mode=="lemma"){ll n=0,bad=0;for(int s=2;s<N;s++)for(int a=1;a<s;a++)if(__gcd(a,s)==1){P S=Spoly(a,s);ll v=0,d=0;for(size_t i=0;i<S.size();i++){if(S[i]<0)bad++;v+=S[i];d+=i*S[i];}
   if(v!=s)bad++;ll ia=inv(a,s);if((((2*d-(ia-a))%s)+s)%s)bad++;n++;}printf("lemma: %lld fractions (s from 2 to %d), %lld failures\n",n,N-1,bad);return 0;}
 if(mode=="pairs"){ll pairs=0,other=0,bad=0;for(int s=2;s<N;s++){map<P,vector<int>>G;for(int a=1;a<s;a++)if(__gcd(a,s)==1)G[Spoly(a,s)].push_back(a);
   for(auto&g:G){auto&L=g.second;for(size_t i=0;i<L.size();i++)for(size_t j=0;j<i;j++){ll a=L[j],b=L[i];pairs++;if(((a-b)*(a*b+1))%s)bad++;if((a*b+1)%s)other++;}}}
   printf("pairs a<b<s<%d same S: %lld ; ab+1 not mult of s: %lld ; violations of s|(a-b)(ab+1): %lld\n",N,pairs,other,bad);return 0;}
 if(mode=="primes"){int np=0,bad=0;for(int p=3;p<N;p++){bool pr=true;for(int d=2;d*d<=p;d++)if(p%d==0){pr=false;break;}if(!pr)continue;np++;
   set<P>D;for(int a=1;a<p;a++)D.insert(Spoly(a,p));size_t e=(p%4==1)?(p+1)/2:(p-1)/2;if(D.size()!=e){bad++;printf("p=%d distinct=%zu expected=%zu\n",p,D.size(),e);}}
   printf("primes 3..%d: %d primes, %d mismatches\n",N-1,np,bad);return 0;}
}
