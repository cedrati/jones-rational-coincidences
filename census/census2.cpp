// Second census, independent of census.c. Uses Theorem 1 as a filter: twins p/q, p/q' satisfy q'+1/q' = q+1/q (mod p),
// or minus that for a mirror image. Inside each bucket the two values J = tr(gT) - u tr(g) are compared: ratio = +-u^k ?
// All arithmetic modulo the prime 2^64-59, at one point u.  Equal polynomials always pass; a false match is possible in principle.
// usage: census2 p0 p1      output: p q1 q2 (one pair per line; -q2 = mirror image of p/q2)
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u;typedef __uint128_t U;static const u P=18446744073709551557ULL;
static u mu(u a,u b){return (U)a*b%P;}static u ad(u a,u b){return ((U)a+b)%P;}static u ng(u a){return a?P-a:0;}
static u pw(u a,u e){u r=1;for(;e;e>>=1,a=mu(a,a))if(e&1)r=mu(r,a);return r;}
int main(int c,char**z){int p0=atoi(z[1])|1,p1=atoi(z[2]);const int K=200000;u x=5555555555555777ULL,xi=pw(x,P-2),de=ad(x,ng(xi)),di=pw(de,P-2),N1=ng(ad(mu(di,di),1));
 vector<u>pos(p1+2);vector<u>nega(p1+2);pos[0]=nega[0]=1;for(int i=1;i<=p1+1;i++)pos[i]=mu(pos[i-1],x),nega[i]=mu(nega[i-1],xi);
 unordered_map<u,int>L;L.reserve(4*K);{u a=1,b=1;for(int k=0;k<=K;k++){L[a]=k;L[b]=-k;a=mu(a,x);b=mu(b,xi);}}
 long maxdeg=0,zeros=0;// every degree occurring in J lies in [-D,D], D = sum of the a_i + number of letters S
 // J of the matrix with first column (-q,p): g = T^-k0 S T^k1 S ...  only the lower row is needed
 auto lower=[&](long p,long q,int sg){// lower right entry of rho, sg=-1: mirror image (u -> 1/u)
   vector<long>a;long r=p,s=q;while(s){long k=(r+s-1)/s;a.push_back(k);long t=k*s-r;r=s;s=t;}// p/q = a1 - 1/(a2 - ...)
   // word S T^a1 S T^a2 ... S acting; row vector (0,1)*...
   u l0=N1,l1=ng(di);u X0=di,E12=1;if(sg<0){l1=di;X0=ng(di);}
   for(long k:a){u A=mu(l0,sg*1>0?pos[k]:nega[k]),B=mu(l1,sg>0?nega[k]:pos[k]);l0=ad(mu(A,X0),mu(B,N1));l1=ad(mu(A,E12),mu(B,ng(X0)));}
   long D=(long)a.size()+1;for(long k:a)D+=k;if(D>maxdeg)maxdeg=D;return l1;};
 long kn=0,pr=0,buck=0;
 for(int p=p0;p<p1;p+=2){vector<int>iv(p,0);map<int,vector<int>>B;for(int q=1;q<p;q++){if(__gcd(p,q)>1)continue;if(!iv[q]){long s=0,t=1,r=p,y=q;while(y){long k=r/y,w=r-k*y;r=y;y=w;w=s-k*t;s=t;t=w;}int i=((s%p)+p)%p;iv[q]=i;iv[i]=q;}
   int i=iv[q];if(q>i||q>p-q||q>p-i)continue;kn++;int t=(q+i)%p;B[min(t,(p-t)%p)].push_back(q);}
  for(auto&b:B)if(b.second.size()>1){buck++;auto&Q=b.second;size_t n=Q.size();vector<u>v(n),m(n);for(size_t i=0;i<n;i++)v[i]=lower(p,Q[i],1),m[i]=lower(p,Q[i],-1);for(size_t i=0;i<n;i++)if(!v[i]||!m[i]){zeros++;fprintf(stderr,"ZERO VALUE at %d/%d\n",p,Q[i]);}
   for(size_t i=0;i<n;i++){u w=pw(v[i],P-2);for(size_t j=i+1;j<n;j++){for(int o=0;o<2;o++){u r=mu(o?m[j]:v[j],w);if(L.count(r)||L.count(ng(r))){printf("%d %d %d\n",p,Q[i],o?-Q[j]:Q[j]);pr++;break;}}}}}}
 fprintf(stderr,"knots up to mirror %ld, buckets %ld, pairs %ld\n",kn,buck,pr);
 fprintf(stderr,"zero values %ld; largest degree bound %ld, so exponents k up to %ld, table up to %d\n",zeros,maxdeg,2*maxdeg,K);
 if(zeros||2*maxdeg>K){fprintf(stderr,"NOT EXHAUSTIVE\n");return 1;}}
