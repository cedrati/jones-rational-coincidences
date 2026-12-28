// Independent recount of census.cpp derivative statistics.
// For each s in [2,N): reps a in [1,s), gcd(a,s)=1, a <= (s - a^-1) mod s.
// "allowed" pair = two distinct reps with the same (a^-1 - a) mod s.
// Jets: Taylor coefficients of S at q = 1+h up to h^3 (exact, __int128), forward matrix product.
// Pairs with equal jets 1..3 are then compared with EXACT polynomials.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef __int128 I; typedef vector<ll> P;
struct T{I c[4];};
static T mul(const T&x,const T&y){T r;for(int m=0;m<4;m++){r.c[m]=0;for(int j=0;j<=m;j++)r.c[m]+=x.c[j]*y.c[m-j];}return r;}
static T addT(const T&x,const T&y){T r;for(int m=0;m<4;m++)r.c[m]=x.c[m]+y.c[m];return r;}
static T neg(const T&x){T r;for(int m=0;m<4;m++)r.c[m]=-x.c[m];return r;}
static I binom(I n,int k){if(k<0||n<k)return 0;I r=1;for(int i=0;i<k;i++)r=r*(n-i)/(i+1);return r;}
vector<int> digits(ll num,ll den){vector<int>c;ll r=num,t=den;while(t){ll k=(r+t-1)/t;assert(k>=2);c.push_back(k);ll z=k*t-r;r=t;t=z;}return c;}
T jetS(int a,int s){vector<int>c=digits((ll)a+s,s);T A{{1,0,0,0}},B{{0,0,0,0}},C{{0,0,0,0}},D{{1,0,0,0}};
  for(int k:c){T q,e;for(int m=0;m<4;m++){q.c[m]=binom(k,m+1);e.c[m]=binom(k-1,m);}
    T nA=addT(mul(A,q),B),nB=neg(mul(A,e)),nC=addT(mul(C,q),D),nD=neg(mul(C,e));A=nA;B=nB;C=nC;D=nD;}
  assert(C.c[0]==s);return C;}
static void trim(P&p){while(!p.empty()&&p.back()==0)p.pop_back();}
static P add(const P&x,const P&y){P r(max(x.size(),y.size()),0);for(size_t i=0;i<x.size();i++)r[i]+=x[i];for(size_t i=0;i<y.size();i++)r[i]+=y[i];trim(r);return r;}
static P qmul(const P&x,int c){if(x.empty())return P();P r(x.size()+c-1,0);ll acc=0;for(size_t j=0;j<r.size();j++){if(j<x.size())acc+=x[j];if(j>=(size_t)c&&j-c<x.size())acc-=x[j-c];r[j]=acc;}trim(r);return r;}
static P shneg(const P&x,int k){if(x.empty())return P();P r(x.size()+k,0);for(size_t i=0;i<x.size();i++)r[i+k]=-x[i];return r;}
P Spoly(int a,int s){vector<int>c=digits((ll)a+s,s);P A{1},B,C,D{1};for(int k:c){P nA=add(qmul(A,k),B),nB=shneg(A,k-1),nC=add(qmul(C,k),D),nD=shneg(C,k-1);A=nA;B=nB;C=nC;D=nD;}return C;}
ll inv(ll a,ll m){ll r0=m,r1=a%m,s0=0,s1=1;while(r1){ll q=r0/r1,t=r0-q*r1;r0=r1;r1=t;t=s0-q*s1;s0=s1;s1=t;}return ((s0%m)+m)%m;}
int main(int argc,char**argv){int N=atoi(argv[1]);ll allowed=0,e1=0,e12=0,e123=0,eq=0,eqall=0,lemmabad=0;
 for(int s=2;s<N;s++){vector<int>K;vector<T>J;vector<ll>key;
  for(int a=1;a<s;a++)if(__gcd(a,s)==1){ll ia=inv(a,s);if(!(a<=((s-ia)%s+s)%s))continue;K.push_back(a);T t=jetS(a,s);J.push_back(t);key.push_back(((ia-a)%s+s)%s);
    // Lemma 2 check: 2 S'(1) = a^-1 - a mod s ; S'(1) = c[1]
    I d=2*t.c[1]-(I)(ia-a);if(d%s!=0)lemmabad++;}
  int n=K.size();map<ll,vector<int>>G;for(int i=0;i<n;i++)G[key[i]].push_back(i);
  for(auto&g:G){auto&v=g.second;for(size_t x=0;x<v.size();x++)for(size_t y=0;y<x;y++){int i=v[x],j=v[y];allowed++;
    bool q1=J[i].c[1]==J[j].c[1],q2=q1&&J[i].c[2]==J[j].c[2],q3=q2&&J[i].c[3]==J[j].c[3];e1+=q1;e12+=q2;e123+=q3;
    if(q3){if(Spoly(K[i],s)==Spoly(K[j],s))eq++;else printf("jet3-equal-but-S-different: s=%d a=%d b=%d\n",s,K[j],K[i]);}}}
 }
 printf("s in [2,%d): allowed %lld ; same S' %lld ; same S',S'' %lld ; same S',S'',S''' %lld ; same S (exact) %lld ; lemma2 failures %lld\n",N,allowed,e1,e12,e123,eq,lemmabad);}
