// Depth of ambiguity for q-deformed denominators.
// For each s in [A,B), reps a (one per {a,-1/a}), group by the PROVED invariants (N = deg S, a*-a).
// In each group, for each pair: equal S?  (hash at 2 random points mod P, P=2^61-1)
// If S differ: kmin = first k>=1 with S^(k)(1) different (Taylor jets at q=1, mod P and mod P2).
// Output: histogram of kmin, and per s the max kmin, with the witnesses.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef unsigned __int128 U;
const int K=16;
struct F{u P; u mul(u a,u b)const{return (u)((U)a*b%P);} u add(u a,u b)const{u r=a+b;return r>=P?r-P:r;} u sub(u a,u b)const{return a>=b?a-b:a+P-b;}};
F f1{(1ull<<61)-1}, f2{1000000000000000003ull};
vector<u> fac1,ifac1,fac2,ifac2;
u pw(const F&f,u a,u e){u r=1;while(e){if(e&1)r=f.mul(r,a);a=f.mul(a,a);e>>=1;}return r;}
void tables(const F&f,vector<u>&fa,vector<u>&ifa,int n){fa.assign(n+1,1);for(int i=1;i<=n;i++)fa[i]=f.mul(fa[i-1],i);ifa.assign(n+1,1);ifa[n]=pw(f,fa[n],f.P-2);for(int i=n;i>0;i--)ifa[i-1]=f.mul(ifa[i],i);}
u C(const F&f,const vector<u>&fa,const vector<u>&ifa,long n,long k){if(k<0||k>n)return 0;return f.mul(fa[n],f.mul(ifa[k],ifa[n-k]));}
vector<int> digits(int a,int s){int r=a+s,t=s;vector<int>c;while(t){int k=(r+t-1)/t;c.push_back(k);int z=k*t-r;r=t;t=z;}return c;}
// jets of S at q=1+h, order 0..K
array<u,K+1> jets(const F&f,const vector<u>&fa,const vector<u>&ifa,const vector<int>&c){
  array<u,K+1>R{},S{};R[0]=1;
  for(int i=(int)c.size()-1;i>=0;i--){int k=c[i];array<u,K+1>A,Bq,z;
    for(int m=0;m<=K;m++){A[m]=C(f,fa,ifa,k,m+1);Bq[m]=C(f,fa,ifa,k-1,m);}
    for(int m=0;m<=K;m++){u v=0;for(int j=0;j<=m;j++){v=f.add(v,f.mul(A[j],R[m-j]));v=f.sub(v,f.mul(Bq[j],S[m-j]));}z[m]=v;}
    S=R;R=z;}
  return S;}
u hashval(const F&f,u x,const vector<int>&c){u R=1,S=0;for(int i=(int)c.size()-1;i>=0;i--){int k=c[i];u xk1=pw(f,x,k-1);u qi=0,p=1;for(int j=0;j<k;j++){qi=f.add(qi,p);p=f.mul(p,x);}u z=f.sub(f.mul(qi,R),f.mul(xk1,S));S=R;R=z;}return S;}
int main(int argc,char**argv){int A=atoi(argv[1]),B=atoi(argv[2]);tables(f1,fac1,ifac1,B+5);tables(f2,fac2,ifac2,B+5);
  map<int,long>hist;long eq=0,pairs=0;int best=0;
  for(int s=A;s<B;s++){map<pair<long,long>,vector<int>>G;
    for(int a=1;a<s;a++){if(__gcd(a,s)!=1)continue;
      long o=a,m=s,x0=1,x1=0;while(m){long q=o/m;tie(o,m)=make_pair(m,o-q*m);tie(x0,x1)=make_pair(x1,x0-q*x1);}int ai=(int)(((x0%s)+s)%s);
      int mate=(s-ai)%s; if(a>mate)continue;          // one rep per {a,-1/a}
      long N=-1;{long x=s,y=a;while(y){N+=x/y;long t=x%y;x=y;y=t;}}
      G[{N,(long)ai-a}].push_back(a);}
    int smax=0;
    for(auto&g:G){auto&L=g.second;if(L.size()<2)continue;
      vector<vector<int>>D;vector<array<u,K+1>>J1,J2;vector<array<u,2>>H;
      for(int a:L){auto c=digits(a,s);D.push_back(c);J1.push_back(jets(f1,fac1,ifac1,c));J2.push_back(jets(f2,fac2,ifac2,c));H.push_back({hashval(f1,1234567891011ull,c),hashval(f1,987654321987ull,c)});}
      for(size_t i=0;i<L.size();i++)for(size_t j=0;j<i;j++){pairs++;
        if(H[i]==H[j]){eq++;continue;}
        int k=1;while(k<=K&&J1[i][k]==J1[j][k]&&J2[i][k]==J2[j][k])k++;
        hist[k]++; if(k>smax)smax=k;
        if(k>=best){best=k;printf("s=%d a=%d b=%d kmin=%d\n",s,L[i],L[j],k);}
      }}
  }
  fprintf(stderr,"[%d,%d) pairs with same (N,a*-a): %ld, equal S: %ld\n",A,B,pairs,eq);
  for(auto&h:hist)fprintf(stderr,"  kmin=%d : %ld\n",h.first,h.second);}
