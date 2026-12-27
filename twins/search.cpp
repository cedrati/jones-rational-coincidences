// For each coincidence (g,g'), cut both words at a common twist into smaller coincidences with the same kappa, recursively.
// Pieces are pairs (x,y), exact elements of PSL2(Z) with rho(y)=D^-1 rho(x) D. Prints the atoms with their type.
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u;typedef __uint128_t U;typedef long long ll;static const u P=(1ULL<<61)-1;
static inline u mu(u a,u b){U x=(U)a*b;u r=(u)(x&P)+(u)(x>>61);return r>=P?r-P:r;}static inline u ad(u a,u b){u r=a+b;return r>=P?r-P:r;}static inline u ng(u a){return a?P-a:0;}
static u pw(u a,u e){u r=1;for(;e;e>>=1,a=mu(a,a))if(e&1)r=mu(r,a);return r;}static u inv(u a){return pw(a,P-2);}
struct M{u a,b,c,d;};static inline M mm(const M&x,const M&y){return {ad(mu(x.a,y.a),mu(x.b,y.c)),ad(mu(x.a,y.b),mu(x.b,y.d)),ad(mu(x.c,y.a),mu(x.d,y.c)),ad(mu(x.c,y.b),mu(x.d,y.d))};}
struct Z2{ll a,b,c,d;};static Z2 zz(const Z2&x,const Z2&y){return {x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d};}
static u X,XI;static M Er;
struct G{Z2 z;M m;};static G operator*(const G&x,const G&y){return {zz(x.z,y.z),mm(x.m,y.m)};}static G inve(const G&x){return {{x.z.d,-x.z.b,-x.z.c,x.z.a},{x.m.d,ng(x.m.b),ng(x.m.c),x.m.a}};}
static G T(ll n){return {{1,n,0,1},{n>=0?pw(X,n):pw(XI,-n),0,0,n>=0?pw(XI,n):pw(X,-n)}};}
static G S_,ID;static ll fl(ll a,ll b){ll q=a/b;return (a%b&&((a<0)!=(b<0)))?q-1:q;}
static G rev(const G&x){static u w=0,wi=0;if(!w){w=mu(Er.c,inv(Er.b));wi=inv(w);}return {{x.z.d,x.z.b,x.z.c,x.z.a},{x.m.a,mu(x.m.c,wi),mu(x.m.b,w),x.m.d}};}
static vector<ll> seq(ll p,ll q){vector<ll>a;int s=1;while(q){a.push_back(s*(p/q));ll r=p%q;p=q;q=r;s=-s;}return a;}
static G word(const vector<ll>&n){G r=S_;for(ll k:n)r=r*T(k)*S_;return r;}
static vector<G>ball;static unordered_map<u,int>LOG;
static ll aa(ll x){return x<0?-x:x;}
static void prefixes(const G&g,vector<G>&out){Z2 z=g.z;G cur=ID;ll a=z.a,c=z.c;vector<G>base;for(int k=0;k<200;k++){if(!c){base.push_back(cur);break;}ll q=a/c;base.push_back(cur);if(q)base.push_back(cur*T(q));cur=cur*T(q)*S_;ll ta=c,tc=-(a-q*c);a=ta;c=tc;}
 set<array<ll,2>>seen;for(auto&b:base)for(auto&y:ball){G x=b*y;ll s=x.z.a<0||(!x.z.a&&x.z.c<0)?-1:1;if(!x.z.c)continue;if(seen.insert({s*x.z.a,s*x.z.c}).second)out.push_back(x);}}// cuts x modulo right T : first column
struct Pr{G x,y;};// rho(y)=+-D^-1 rho(x) D
static bool ok(const G&x,const G&y,u ka){// y.b=ka*x.b, y.c=x.c/ka, same diagonal, up to a common sign
 for(int s=0;s<2;s++){auto f=[&](u v){return s?ng(v):v;};if(y.m.a==f(x.m.a)&&y.m.d==f(x.m.d)&&y.m.b==f(mu(ka,x.m.b))&&mu(ka,y.m.c)==f(x.m.c))return true;}return false;}
static ll n_(const G&x){return aa(x.z.c);}
static string typ(const Pr&p,u ka){ll t=aa(p.x.z.a+p.x.z.d);G r=rev(p.x);// up to T conj: y = T^i r T^j ?
 auto same=[&](const G&a,const G&b){if(aa(a.z.c)!=aa(b.z.c))return false;ll c=aa(a.z.c);ll s=a.z.c<0?-1:1,s2=b.z.c<0?-1:1;ll A=((s*a.z.a-s2*b.z.a)%c),D=((s*a.z.d-s2*b.z.d)%c);return A%c==0&&D%c==0;};
 string o;if(same(p.y,p.x))o+="id ";if(same(p.y,r))o+="rev ";if(!getenv("ONLY")){if(t==2)o+="T ";if(t==0)o+="S ";if(t==1)o+="R ";}return o;}
static int EXTRA=0;
static map<array<ll,3>,int>memo;
// try to cut (g,h); returns pieces
static bool cut(const Pr&p,u ka,Pr&l,Pr&r,ll&bestv){vector<G>c1,c2;prefixes(p.x,c1);prefixes(p.y,c2);ll N=n_(p.x);bestv=LLONG_MAX;
 // key of a cut: diagonal products  x0.c*x1.b / x.d is preserved.  x0=c, x1=c^-1 x ; use (x0.m.a up to z^k ... ) -> hash alpha = x0.c * x1.b
 unordered_map<u,vector<int>>mp;u id1=inv(p.x.m.d),id2=inv(p.y.m.d);
 for(size_t i=0;i<c2.size();i++){G r1=inve(c2[i])*p.y;if(!r1.z.c||n_(c2[i])>=N||n_(r1)>=N)continue;mp[mu(mu(c2[i].m.c,r1.m.b),id2)].push_back(i);}
 for(auto&x0:c1){G x1=inve(x0)*p.x;if(!x1.z.c||n_(x0)>=N||n_(x1)>=N)continue;auto it=mp.find(mu(mu(x0.m.c,x1.m.b),id1));if(it==mp.end())continue;
  for(int i:it->second){const G&y0=c2[i];if(n_(y0)!=n_(x0))continue;// y0 up to right twist: diag: y0 T^k ~ D^-1 x0 D : a: x0.a = +-y0.a z^k
    u q=mu(x0.m.a,inv(y0.m.a));for(int s=0;s<2;s++){auto L=LOG.find(s?ng(q):q);if(L==LOG.end())continue;G y=y0*T(L->second);if(!ok(x0,y,ka))continue;G y1=inve(y)*p.y;if(!ok(x1,y1,ka))continue;ll v=max(n_(x0),n_(x1));if(v<bestv){bestv=v;l={x0,y};r={x1,y1};}}}}
 return bestv!=LLONG_MAX;}
static double FAC=1;static vector<pair<ll,pair<Pr,Pr>>> cuts(const Pr&p,u ka,double fac){vector<pair<ll,pair<Pr,Pr>>>out;vector<G>c1,c2;prefixes(p.x,c1);prefixes(p.y,c2);ll N=(ll)(n_(p.x)*fac);
 // key of a cut: diagonal products  x0.c*x1.b / x.d is preserved.  x0=c, x1=c^-1 x ; use (x0.m.a up to z^k ... ) -> hash alpha = x0.c * x1.b
 unordered_map<u,vector<int>>mp;u id1=inv(p.x.m.d),id2=inv(p.y.m.d);
 for(size_t i=0;i<c2.size();i++){G r1=inve(c2[i])*p.y;if(!r1.z.c||n_(c2[i])>=N||n_(r1)>=N)continue;mp[mu(mu(c2[i].m.c,r1.m.b),id2)].push_back(i);}
 for(auto&x0:c1){G x1=inve(x0)*p.x;if(!x1.z.c||n_(x0)>=N||n_(x1)>=N)continue;auto it=mp.find(mu(mu(x0.m.c,x1.m.b),id1));if(it==mp.end())continue;
  for(int i:it->second){const G&y0=c2[i];if(n_(y0)!=n_(x0))continue;// y0 up to right twist: diag: y0 T^k ~ D^-1 x0 D : a: x0.a = +-y0.a z^k
    u q=mu(x0.m.a,inv(y0.m.a));for(int s=0;s<2;s++){auto L=LOG.find(s?ng(q):q);if(L==LOG.end())continue;G y=y0*T(L->second);if(!ok(x0,y,ka))continue;G y1=inve(y)*p.y;if(!ok(x1,y1,ka))continue;ll v=max(n_(x0),n_(x1));out.push_back({v,{Pr{x0,y},Pr{x1,y1}}});}}}
 sort(out.begin(),out.end(),[](auto&a,auto&b){return a.first<b.first;});return out;}
static bool norm_pair(const G&g,G k,Pr&o,u&ka){u q1=mu(g.m.a,inv(k.m.a));int e=0;bool f=false;for(int s=0;s<2&&!f;s++){auto L=LOG.find(s?ng(q1):q1);if(L!=LOG.end()){e=L->second;f=true;}}if(!f)return false;k=k*T(e);ka=mu(k.m.b,inv(g.m.b));if(!ok(g,k,ka)){ka=ng(ka);if(!ok(g,k,ka))return false;}o={g,k};return true;}
static string frac(const G&x){ll c=n_(x),q=((x.z.a*(x.z.c<0?-1:1))%c+c)%c;return to_string(c)+"/"+to_string(q);}
// depth = number of nested flips used; returns the leaves
static string zs(const G&g){return to_string(g.z.a)+","+to_string(g.z.b)+","+to_string(g.z.c)+","+to_string(g.z.d);}static string ps(const Pr&p){return "<"+zs(p.x)+"|"+zs(p.y)+">";}
struct Res{bool good;int flips;set<string>S;string tree;};
static map<string,Res>mem;
static Res solve(const Pr&w,u ka,bool canflip,int lev){if(!w.x.z.c)return {true,0,{},"L"+ps(w)};string t=typ(w,ka);if(t.size())return {true,0,{t},"L"+ps(w)};
 string key=ps(w)+(canflip?"f":"n");auto it=mem.find(key);if(it!=mem.end())return it->second;
 Pr l,r;ll v;Res best{false,0,{"NEW"+frac(w.x)+">"+frac(w.y)},"NEW"+frac(w.x)+">"+frac(w.y)};
 vector<pair<ll,pair<Pr,Pr>>> al;if(lev==0)al=cuts(w,ka,FAC);else if(cut(w,ka,l,r,v))al={{v,{l,r}}};int lim=0;set<ll>vs;for(auto&cc:al){if(best.good||lim>2000)break;if(lev==0&&!vs.insert(cc.first*1000003+n_(cc.second.first.x)).second)continue;lim++;l=cc.second.first;r=cc.second.second;Res A=solve(l,ka,true,lev+1),B=solve(r,ka,true,lev+1);Res c{A.good&&B.good,max(A.flips,B.flips),A.S,"J"+ps(w)+"("+A.tree+B.tree+")"};c.S.insert(B.S.begin(),B.S.end());if(c.good||best.tree.substr(0,3)=="NEW")best=c;}
 if(!best.good&&canflip){Pr o;u k2;if(norm_pair(w.x,rev(w.y),o,k2)){Res f=solve(o,k2,false,lev);if(f.good){f.flips++;f.tree="F"+ps(w)+"("+f.tree+")";best=f;}}}
 mem[key]=best;return best;}
int main(int c,char**z){int R=atoi(z[1]),EX=atoi(z[2]);if(getenv("FAC"))FAC=atof(getenv("FAC"));X=1234567890123457ULL;XI=inv(X);u de=ad(X,ng(XI)),di=inv(de);Er={di,1,ng(ad(mu(di,di),1)),ng(di)};ID={{1,0,0,1},{1,0,0,1}};S_={{0,-1,1,0},Er};
 for(int n=-300;n<=300;n++)LOG[n>=0?pw(X,n):pw(XI,-n)]=n;
 vector<G>cur={ID};ball=cur;for(int r=0;r<R;r++){vector<G>nx;for(auto&y:cur)for(int e=-EX;e<=EX;e++)if(e)nx.push_back(y*T(e)*S_);for(auto&w:nx)ball.push_back(w);cur=nx;}
 map<string,long>types;map<string,string>ex;string line;long cl=0,prs=0,bad=0,prim=0;map<string,long>res;
 while(getline(cin,line)){stringstream ss(line);ll p,q;ss>>p;vector<ll>Q;while(ss>>q)Q.push_back(q);cl++;mem.clear();
  auto mk=[&](ll q){auto s=seq(p,aa(q));if(q<0)for(ll&v:s)v=-v;return word(s);};
  for(size_t i=0;i<Q.size();i++)for(size_t j=i+1;j<Q.size();j++){prs++;G g=mk(Q[i]),h=mk(Q[j]);
   Res b{false,9,{},"none"};for(int o=0;o<2;o++){Pr w;u ka;if(!norm_pair(g,o?rev(h):h,w,ka))continue;Res r=solve(w,ka,false,0);if(r.good&&(!b.good||r.flips<b.flips))b=r;else if(!b.good&&b.tree=="none")b=r;}
   bool done=b.good;string best;if(done){best="flips "+to_string(b.flips)+" ";for(auto&t:b.S)best+="["+t+"]";if(getenv("TREE"))printf("%lld %lld %lld ok %d %s\n",p,Q[i],Q[j],b.flips,b.tree.c_str());}else best=b.tree;
   if(!done){bad++;printf("%lld %lld %lld %s\n",p,Q[i],Q[j],best.c_str());}else res[best]++;}}
 fprintf(stderr,"classes %ld pairs %ld not decomposed %ld\n",cl,prs,bad);vector<pair<long,string>>v;for(auto&x:res)v.push_back({-x.second,x.first});sort(v.begin(),v.end());for(size_t i=0;i<v.size()&&i<25;i++)fprintf(stderr,"%6ld %s\n",-v[i].first,v[i].second.c_str());}
