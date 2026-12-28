// Census of entry-coincidences of rho_u(gamma_a), gamma_a=(a,b;s,a*), for s in [S0,S1).
// Objects (Laurent polys in u, up to +-u^k): Sig=C (lower-left, model 1), J=C-delta*D (Jones),
// NS = N*Sig (N=u^2-1+u^-2), control NJ = N*J.
// Types: SS (Sig_a~Sig_b), JJ, JS (J_a~Sig_b), JNS (J_a~N Sig_b), ctrl NJS (N J_a ~ Sig_b).
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
struct P { ll lo; vector<ll> c; }; // coeff of u^(lo+i)
static void trim(P&p){ size_t i=0; while(i<p.c.size()&&p.c[i]==0) i++; if(i==p.c.size()){p.c.clear();p.lo=0;return;}
  size_t j=p.c.size(); while(p.c[j-1]==0) j--; p.lo+=i; p.c=vector<ll>(p.c.begin()+i,p.c.begin()+j);}
static ll at(const P&p,ll e){ ll i=e-p.lo; return (i>=0&&i<(ll)p.c.size())?p.c[i]:0; }
static P addsh(const P&x,ll kx,ll cx,const P&y,ll ky,ll cy){ // cx*u^kx*x + cy*u^ky*y
  if(x.c.empty()&&y.c.empty()) return P{0,{}};
  ll lo=LLONG_MAX,hi=LLONG_MIN;
  if(!x.c.empty()){lo=min(lo,x.lo+kx);hi=max(hi,x.lo+kx+(ll)x.c.size()-1);}
  if(!y.c.empty()){lo=min(lo,y.lo+ky);hi=max(hi,y.lo+ky+(ll)y.c.size()-1);}
  P r{lo,vector<ll>(hi-lo+1,0)};
  for(size_t i=0;i<x.c.size();i++) r.c[x.lo+kx+i-lo]+=cx*x.c[i];
  for(size_t i=0;i<y.c.size();i++) r.c[y.lo+ky+i-lo]+=cy*y.c[i];
  trim(r); return r;}
static P mulh(const P&x,ll k){ // x*h_k, h_k=(u^k-u^-k)/(u-u^-1)
  if(k==0||x.c.empty()) return P{0,{}};
  ll sg=k>0?1:-1; k=llabs(k);
  ll lo=x.lo-(k-1), hi=x.lo+(ll)x.c.size()-1+(k-1);
  // prefix with stride 2 over exponents
  ll n=x.c.size(); vector<ll> pre(n+2,0); // pre[i+2]=x[i]+pre[i]
  for(ll i=0;i<n;i++) pre[i+2]=x.c[i]+pre[i];
  auto PS=[&](ll i)->ll{ // sum x[j], j<=i, j==i mod 2
     if(i<0) return 0; if(i>=n){ ll t=n-1; if((t-i)%2) t--; i=t; if(i<0) return 0;} return pre[i+2];};
  P r{lo,vector<ll>(hi-lo+1,0)};
  for(ll e=lo;e<=hi;e++){ ll i=e-x.lo; r.c[e-lo]=sg*(PS(i+k-1)-PS(i-k-1)); }
  trim(r); return r;}
// lower row (C,D) of rho(gamma)
static void lowrow(ll a,ll b,ll c,ll d,P&C,P&D){
  P x{0,{0}}, y{0,{1}}; // row vector (0,1) * rho(...) gives lower row
  x.c.clear();
  while(c!=0){
    ll k=(ll)floor((long double)a/c); while(a-k*c<0&&c>0) k--; while(a-k*c>=c&&c>0) k++;
    if(c<0){ while(a-k*c>0) k++; while(a-k*c<=c) k--; }
    // (x,y)*(u^k,h_k;0,u^-k) = (x u^k, x h_k + y u^-k)
    P nx=addsh(x,k,1,P{0,{}},0,0); P hy=mulh(x,k); P ny=addsh(hy,0,1,y,-k,1); x=nx; y=ny;
    a-=k*c; b-=k*d;
    // *S: (x,y)*(0,-1;1,0)=(y,-x)
    P t=x; x=y; y=addsh(t,0,-1,P{0,{}},0,0);
    ll na=c,nb=d,nc=-a,nd=-b; a=na;b=nb;c=nc;d=nd;
  }
  ll sg=a, k=sg*b;
  P nx=addsh(x,k,sg,P{0,{}},0,0); P hy=mulh(x,k); P ny=addsh(hy,0,sg,y,-k,sg);
  C=nx; D=ny;}


static vector<ll> normv(const P&p){ vector<ll> v=p.c; if(!v.empty()&&v[0]<0) for(auto&z:v) z=-z; return v; }
static unsigned long long hv(const vector<ll>&v){ unsigned long long h=1469598103934665603ULL; for(ll z:v){ h^=(unsigned long long)z+0x9e3779b97f4a7c15ULL; h*=1099511628211ULL; h^=h>>29;} h^=v.size()*0x100000001b3ULL; return h;}
int main(int argc,char**argv){
  ll S0=atoll(argv[1]),S1=atoll(argv[2]); string pre=argc>3?argv[3]:"out";
  FILE*fp=fopen((pre+"_pairs.txt").c_str(),"w"); FILE*fs=fopen((pre+"_stats.txt").c_str(),"w");
  const char* TN[5]={"SS","JJ","JS","JNS","NJS"};
  ll tot[5]={0}; ll stJ[4]={0}, stS[4]={0}; ll nfrac=0;
  for(ll s=S0;s<S1;s++){
    vector<ll> as; for(ll a=1;a<s;a++) if(__gcd(a,s)==1) as.push_back(a);
    int n=as.size(); vector<int> idx(s,-1); for(int i=0;i<n;i++) idx[as[i]]=i;
    vector<vector<ll>> O[4]; for(int t=0;t<4;t++) O[t].resize(n); // 0 Sig,1 J,2 NSig,3 NJ
    vector<ll> inv(n), spanJ(n), spanS(n), IJ(n), IS(n);
    for(int i=0;i<n;i++){ ll a=as[i]; ll ai=1; { ll g0=s,g1=a,x0=0,x1=1; while(g1){ll q=g0/g1; ll t=g0-q*g1; g0=g1; g1=t; t=x0-q*x1; x0=x1; x1=t;} ai=((x0%s)+s)%s; }
      inv[i]=ai; ll b=(a*ai-1)/s; P C,D; lowrow(a,b,s,ai,C,D);
      // J = C - (u-1/u) D
      P J=addsh(C,0,1,addsh(D,1,-1,D,-1,1),0,1);
      P NS=addsh(addsh(C,2,1,C,0,-1),0,1,C,-2,1);
      P NJ=addsh(addsh(J,2,1,J,0,-1),0,1,J,-2,1);
      // sanity: values at 1
      ll vC=0,vJ=0; for(ll z:C.c) vC+=z; for(ll z:J.c) vJ+=z; if(vC!=s||vJ!=s){fprintf(stderr,"BAD %lld %lld\n",s,a);return 1;}
      if(C.lo!=-(C.lo+(ll)C.c.size()-1)){fprintf(stderr,"notcentered %lld %lld\n",s,a);return 1;}
      for(ll z:C.c) if(z<0){fprintf(stderr,"negS\n");return 1;}
      for(ll z:J.c) if(z<0){fprintf(stderr,"negJ %lld %lld\n",s,a);return 1;}
      O[0][i]=normv(C);O[1][i]=normv(J);O[2][i]=normv(NS);O[3][i]=normv(NJ);
      ll hiJ=J.lo+(ll)J.c.size()-1; spanJ[i]=hiJ-J.lo; spanS[i]=C.c.size()-1;
      // exact slope of J centred: sigma1(J) = -(a+a*) (claimed); store invariant a+a*+s*(lo+hi)/2 (times 2)
      ll sl=0; for(size_t k=0;k<J.c.size();k++) sl+=J.c[k]*(J.lo+(ll)k);
      if(sl!=-(a+ai)){fprintf(stderr,"slopeJ fails %lld %lld %lld\n",s,a,sl);return 1;}
      IJ[i]=2*(a+ai)+s*(J.lo+hiJ); IS[i]=ai-a; { ll NN=(C.c.size()-1)/2; if(J.lo!=-NN-2||hiJ!=NN||J.c[0]==0){fprintf(stderr,"center fails %lld %lld\n",s,a);return 1;} }
      nfrac++;
    }
    // orbit id under {a,-a,1/a,-1/a}
    vector<int> orb(n); for(int i=0;i<n;i++){ ll a=as[i]; ll m=min(min(a,s-a),min(inv[i],s-inv[i])); orb[i]=m; }
    // hash maps for targets
    int XT[5]={0,1,1,1,3}, YT[5]={0,1,0,2,0};
    for(int t=0;t<5;t++){
      unordered_map<unsigned long long,vector<int>> mp; mp.reserve(2*n);
      for(int j=0;j<n;j++) mp[hv(O[YT[t]][j])].push_back(j);
      set<pair<int,int>> seen;
      for(int i=0;i<n;i++){ auto it=mp.find(hv(O[XT[t]][i])); if(it==mp.end()) continue;
        for(int j:it->second){ if(O[XT[t]][i]!=O[YT[t]][j]) continue;
          if(t<=1 && orb[i]==orb[j]) continue;
          int o1=orb[i],o2=orb[j]; if(t<=1&&o1>o2) swap(o1,o2);
          if(seen.count({o1,o2})) continue; seen.insert({o1,o2});
          fprintf(fp,"%s %lld %lld %lld\n",TN[t],s,as[i],as[j]); tot[t]++; }
      }
    }
    // strength statistics on unordered pairs {a,b} (no orbit reduction), Jones: b not in {a,1/a}; Sig: b not in {a,-1/a}
    { map<ll,vector<int>> g; for(int i=0;i<n;i++) g[(as[i]+inv[i])%s].push_back(i);
      for(auto&kv:g){ auto&v=kv.second; for(size_t x=0;x<v.size();x++) for(size_t y=x+1;y<v.size();y++){ int i=v[x],j=v[y];
          if(as[j]==inv[i]) continue; stJ[0]++; if(spanJ[i]!=spanJ[j]) continue; stJ[1]++; if(IJ[i]!=IJ[j]) continue; stJ[2]++; if(O[1][i]==O[1][j]) stJ[3]++; }}}
    { map<ll,vector<int>> g; for(int i=0;i<n;i++) g[((inv[i]-as[i])%s+s)%s].push_back(i);
      for(auto&kv:g){ auto&v=kv.second; for(size_t x=0;x<v.size();x++) for(size_t y=x+1;y<v.size();y++){ int i=v[x],j=v[y];
          if(as[j]==s-inv[i]) continue; stS[0]++; if(spanS[i]!=spanS[j]) continue; stS[1]++; if(IS[i]!=IS[j]) continue; stS[2]++; if(O[0][i]==O[0][j]) stS[3]++; }}}
  }
  fprintf(fs,"range %lld %lld fractions %lld\n",S0,S1,nfrac);
  for(int t=0;t<5;t++) fprintf(fs,"%s orbitpairs %lld\n",TN[t],tot[t]);
  fprintf(fs,"Jones pairs: congr %lld +span %lld +exact %lld equal %lld\n",stJ[0],stJ[1],stJ[2],stJ[3]);
  fprintf(fs,"Sigma pairs: congr %lld +N %lld +exact %lld equal %lld\n",stS[0],stS[1],stS[2],stS[3]);
  fclose(fp); fclose(fs); return 0;}
