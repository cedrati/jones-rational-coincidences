// two-block diagonal pumping candidates (hash mod 2^61-1, 2 points). Output candidates for exact check in Python.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 U;
const u64 P=(1ull<<61)-1; u64 mulm(u64 a,u64 b){U t=(U)a*b;u64 r=(u64)(t&P)+(u64)(t>>61);return r>=P?r-P:r;}
u64 addm(u64 a,u64 b){u64 r=a+b;return r>=P?r-P:r;} u64 subm(u64 a,u64 b){return a>=b?a-b:a+P-b;}
struct M{u64 a,b,c,d;}; M mm(const M&x,const M&y){return {addm(mulm(x.a,y.a),mulm(x.b,y.c)),addm(mulm(x.a,y.b),mulm(x.b,y.d)),addm(mulm(x.c,y.a),mulm(x.d,y.c)),addm(mulm(x.c,y.b),mulm(x.d,y.d))};}
const u64 PT[2]={1234567890123ull,987654321987ull};
u64 pw(u64 b,long long e){u64 r=1;while(e){if(e&1)r=mulm(r,b);b=mulm(b,b);e>>=1;}return r;}
int MAXB;
struct Wd{string w;int n; vector<vector<M>> blk[2]; // blk[e][i][j-i]
 u64 S[2]; int low; };
// exact low degree of entry & entry hash at t=1
vector<long long> polymulv(const vector<long long>&a,const vector<long long>&b){vector<long long>r(a.size()+b.size()-1,0);for(size_t i=0;i<a.size();i++)if(a[i])for(size_t j=0;j<b.size();j++)r[i+j]+=a[i]*b[j];return r;}
void prep(Wd&W){W.n=W.w.size();int n=W.n;
 for(int e=0;e<2;e++){M R={PT[e],1,0,1},L={PT[e],0,PT[e],1};W.blk[e].assign(n+1,{});
  for(int i=0;i<=n;i++){M X={1,0,0,1};W.blk[e][i].push_back(X);for(int j=i+1;j<=n;j++){X=mm(X,W.w[j-1]=='R'?R:L);W.blk[e][i].push_back(X);}}
  M F=W.blk[e][0][n]; W.S[e]= W.w[n-1]=='L'?F.c:F.d;}
 // exact low degree: entry polynomial; compute with vectors
 typedef vector<long long> V; V q={0,1},o={1},z={0};
 V A=o,B=z,C=z,D=o; // matrix
 for(char ch:W.w){ // multiply by R=[[q,1],[0,1]] or L=[[q,0],[q,1]]
   V nA,nB,nC,nD; auto add=[](V x,V y){if(x.size()<y.size())swap(x,y);for(size_t i=0;i<y.size();i++)x[i]+=y[i];return x;};
   if(ch=='R'){nA=polymulv(A,q);nB=add(A,B);nC=polymulv(C,q);nD=add(C,D);}else{nA=add(polymulv(A,q),polymulv(B,q));nB=B;nC=add(polymulv(C,q),polymulv(D,q));nD=D;}
   A=nA;B=nB;C=nC;D=nD;}
 V&E=W.w[W.n-1]=='L'?C:D; int k=0;while(E[k]==0)k++; W.low=k;}
u64 Eval(const Wd&W,int e,int i,int j,int k,int l,int t){ // A B1^t C B2^t D
 const auto&b=W.blk[e]; M X=b[0][i]; for(int r=0;r<t;r++)X=mm(X,b[i][j-i]); X=mm(X,b[j][k-j]); for(int r=0;r<t;r++)X=mm(X,b[k][l-k]); X=mm(X,b[l][W.n-l]);
 return W.w[W.n-1]=='L'?X.c:X.d;}
struct K{int len1;u64 t1a,t1b;int len2;u64 t2a,t2b,h0,h2; bool operator<(const K&o)const{return tie(len1,t1a,t1b,len2,t2a,t2b,h0,h2)<tie(o.len1,o.t1a,o.t1b,o.len2,o.t2a,o.t2b,o.h0,o.h2);} bool operator==(const K&o)const{return !(*this<o)&&!(o<*this);} };
vector<pair<K,array<int,4>>> keys(const Wd&W){vector<pair<K,array<int,4>>> out;int n=W.n;
 vector<array<int,2>>bl;for(int i=0;i<n;i++)for(int j=i+1;j<=min(n,i+MAXB);j++)bl.push_back({i,j});
 auto tr=[&](int e,int i,int j){const M&X=W.blk[e][i][j-i];return addm(X.a,X.d);};
 for(auto&x:bl)for(auto&y:bl){if(y[0]<x[1])continue;
   array<u64,3> p={(u64)(x[1]-x[0]),tr(0,x[0],x[1]),tr(1,x[0],x[1])},r={(u64)(y[1]-y[0]),tr(0,y[0],y[1]),tr(1,y[0],y[1])};
   if(r<p)swap(p,r);
   u64 iq=pw(PT[0],P-1-1); u64 nl=pw(iq,W.low);
   u64 h0=mulm(Eval(W,0,x[0],x[1],y[0],y[1],0),nl), h2=mulm(Eval(W,0,x[0],x[1],y[0],y[1],2),nl);
   out.push_back({K{(int)p[0],p[1],p[2],(int)r[0],r[1],r[2],h0,h2},{x[0],x[1],y[0],y[1]}});}
 sort(out.begin(),out.end(),[](auto&a,auto&b){return a.first<b.first;});return out;}
int main(int argc,char**argv){MAXB=atoi(argv[1]);int s,a,b,nu,nv;
 while(cin>>s>>a>>b>>nu>>nv){vector<int>num(nu+nv);vector<Wd>W(nu+nv);for(int i=0;i<nu+nv;i++){cin>>num[i]>>W[i].w;prep(W[i]);}
  bool found=false; map<int,vector<pair<K,array<int,4>>>> kc;
  for(int x=0;x<nu&&!found;x++)for(int y=nu;y<nu+nv&&!found;y++){
    int e=W[x].low-W[y].low;
    // S equal? compare raw entries / q^low
    bool eqS=true;for(int h=0;h<2;h++){u64 l=mulm(W[x].S[h],pw(PT[h],0));u64 r=mulm(W[y].S[h],1);
       // raw_x * q^low_y == raw_y * q^low_x
       if(mulm(W[x].S[h],pw(PT[h],W[y].low))!=mulm(W[y].S[h],pw(PT[h],W[x].low)))eqS=false;}
    if(!eqS)continue;
    if(!kc.count(x))kc[x]=keys(W[x]); if(!kc.count(y))kc[y]=keys(W[y]);
    auto&ku=kc[x];auto&kv=kc[y];size_t p=0,r=0;
    while(p<ku.size()&&r<kv.size()&&!found){
      if(ku[p].first<kv[r].first){p++;continue;} if(kv[r].first<ku[p].first){r++;continue;}
      size_t p2=p;while(p2<ku.size()&&ku[p2].first==ku[p].first)p2++; size_t r2=r;while(r2<kv.size()&&kv[r2].first==kv[r].first)r2++;
      for(size_t i=p;i<p2&&!found;i++){auto&A=ku[i].second; u64 hu[3][2];int ts[3]={0,2,3};
        for(int t=0;t<3;t++)for(int h=0;h<2;h++)hu[t][h]=Eval(W[x],h,A[0],A[1],A[2],A[3],ts[t]);
        for(size_t j=r;j<r2&&!found;j++){auto&B=kv[j].second;bool ok=true;
          { u64 hv=Eval(W[y],0,B[0],B[1],B[2],B[3],0); u64 L= e>=0? hu[0][0]: mulm(hu[0][0],pw(PT[0],-e)); u64 Rr= e>=0? mulm(hv,pw(PT[0],e)):hv; if(L!=Rr) continue; }
          for(int t=0;t<3&&ok;t++)for(int h=0;h<2&&ok;h++){u64 hv=Eval(W[y],h,B[0],B[1],B[2],B[3],ts[t]);
             u64 L= e>=0? hu[t][h]: mulm(hu[t][h],pw(PT[h],-e)); u64 Rr= e>=0? mulm(hv,pw(PT[h],e)):hv; if(L!=Rr)ok=false;}
          if(ok){found=true;printf("%d %d %d %d %s %d %d %d %d %d %s %d %d %d %d\n",s,a,b,num[x],W[x].w.c_str(),A[0],A[1],A[2],A[3],num[y],W[y].w.c_str(),B[0],B[1],B[2],B[3]);}}}
      p=p2;r=r2;}
  }
  if(!found)printf("%d %d %d None\n",s,a,b); fflush(stdout);}}
