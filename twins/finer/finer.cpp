// Finer test. Gamma' = { x in Gamma_t : rho(T^t x T^-t) = +- D^-1 rho(x) D at a point u0 of F_l } contains G_kappa and has finite index.
// Same criterion as Theorem 13 on Gamma'. For each orientation, points u0 are tried until the classes differ (then: DIFF, with l and u0).
// usage: ./finer MAXSIZE l1 l2 ... < pairs.txt ; output per orientation: D0 = already different in H(Gamma_t); Dl,u0 = different at that point; same; -
#include <bits/stdc++.h>
using namespace std;typedef long long ll;typedef __int128 L;
static ll md(L a,ll m){ll r=(ll)(a%m);return r<0?r+m:r;}
static ll eg(ll a,ll b,ll&x,ll&y){if(!b){x=a<0?-1:1;y=0;return a<0?-a:a;}ll u,v,g=eg(b,a%b,u,v);x=v;y=u-(a/b)*v;return g;}
static ll inv(ll a,ll p){ll x,y;eg(md(a,p),p,x,y);return md(x,p);}
struct Z{L a,b,c,d;};static Z mm(const Z&x,const Z&y){return {x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d};}static Z iv(const Z&x){return {x.d,-x.b,-x.c,x.a};}
static int l;struct M{int a,b,c,d;};static M mu(const M&x,const M&y){return {(x.a*y.a+x.b*y.c)%l,(x.a*y.b+x.b*y.d)%l,(x.c*y.a+x.d*y.c)%l,(x.c*y.b+x.d*y.d)%l};}static M ad(const M&x){return {x.d,(l-x.b)%l,(l-x.c)%l,x.a};}
static int U0;static M Sm;static vector<int>pw;// powers of u0, period l-1
static M rho(Z x){M r={1,0,0,1};auto T=[&](L k){int e=(int)md(k,l-1);r=mu(r,M{pw[e],0,0,pw[(l-1-e)%(l-1)]});};while(x.c){L k=x.a/x.c;T(k);x.a-=k*x.c;x.b-=k*x.d;r=mu(r,Sm);Z y={x.c,x.d,-x.a,-x.b};x=y;}T(x.a*x.b);if(x.a<0){r.a=(l-r.a)%l;r.b=(l-r.b)%l;r.c=(l-r.c)%l;r.d=(l-r.d)%l;}return r;}
struct C{ll A,B,D;bool operator<(const C&o)const{return tie(A,B,D)<tie(o.A,o.B,o.D);}};
static C hnf(L a,L b,L c,L d){while(c){L q=a/c;L t=a-q*c;a=c;c=t;t=b-q*d;b=d;d=t;}if(a<0){a=-a;b=-b;}if(d<0)d=-d;return {(ll)a,md(b,(ll)d),(ll)d};}
static bool potential(const vector<int>&S,const vector<int>&T,const Z&g,const Z&ht,bool&err){size_t m=S.size();vector<int>Ti(m);for(size_t i=0;i<m;i++)Ti[T[i]]=i;vector<ll>f(m,0);err=false;
 auto walk=[&](Z x,int s){int cur=0;auto tn=[&](L k){for(;k>0;k--){f[cur]+=s;cur=T[cur];}for(;k<0;k++){cur=Ti[cur];f[cur]-=s;}};while(x.c){L k=x.a/x.c;tn(k);x.a-=k*x.c;x.b-=k*x.d;f[cur]+=s;cur=S[cur];Z y={x.c,x.d,-x.a,-x.b};x=y;}tn(x.a*x.b);return cur==0;};
 if(!walk(g,1)||!walk(ht,-1)){err=true;return true;}vector<int>F(m,-1);int nf=0;for(size_t i=0;i<m;i++)if(F[i]<0){int x=i;while(F[x]<0){F[x]=nf;x=T[x];}nf++;}
 vector<vector<int>>mem(nf);for(size_t i=0;i<m;i++)mem[F[i]].push_back(i);vector<ll>N(nf);vector<char>se(nf,0);vector<int>st={0};se[0]=1;
 while(!st.empty()){int a=st.back();st.pop_back();for(int x:mem[a]){int y=S[x];if(y==x)continue;ll w=N[a]-(f[x]-f[y]);int B=F[y];if(!se[B]){se[B]=1;N[B]=w;st.push_back(B);}else if(N[B]!=w)return false;}}return true;}
int main(int cc,char**z){size_t MAXS=atoll(z[1]);vector<int>ls;for(int i=2;i<cc;i++)ls.push_back(atoi(z[i]));string line;while(getline(cin,line)){ll p,q1,q2;stringstream(line)>>p>>q1>>q2;q1=md(q1,p);q2=md(q2,p);string out;
 int fo=__gcd(llabs(q2-q1),p)>=__gcd(llabs(inv(q2,p)-q1),p)?0:1;for(int oo=0;oo<2;oo++){int o=oo?1-fo:fo;ll q=o?inv(q2,p):q2;ll d=inv(-q1,p);Z g={-q1,(-(L)q1*d-1)/p,p,d};ll d2=d+q-q1;if((-(L)q*d2-1)%p){out+=" ERR";continue;}Z h={-q,(-(L)q*d2-1)/p,p,d2};Z ht={h.d,h.b,h.c,h.a};
  ll n=-(q-q1),b=p,G=__gcd(llabs(n),b);n/=G;b/=G;if(b==1){out+=" -";break;}
  map<C,int>id;vector<C>v;vector<Z>Y;auto get=[&](C k,Z y){auto r=id.emplace(k,(int)v.size());if(r.second){v.push_back(k);Y.push_back(y);}return r.first->second;};
  vector<int>S,T;get(hnf(b,n,0,b),Z{1,0,0,1});const Z zS={0,-1,1,0},zT={1,1,0,1};bool big=false;for(size_t i=0;i<v.size();i++){C k=v[i];Z y=Y[i];S.push_back(get(hnf(k.B,-(L)k.A,k.D,0),mm(y,zS)));T.push_back(get(hnf(k.A,(L)k.A+k.B,0,k.D),mm(y,zT)));if(v.size()>MAXS){big=true;break;}}
  if(big){out+=" big";continue;}bool err;if(!potential(S,T,g,ht,err)){out+=" D0";continue;}if(err){out+=" ERR0";continue;}
  // generators gamma_i,w = y_i w y_j^-1 and their conjugates by T^t
  size_t m=v.size();auto conj=[&](const Z&x){// T^t x T^-t , t=n/b
    L B=(L)b*b*x.b+(L)n*b*(x.d-x.a)-(L)n*n*x.c;return Z{x.a+n*(x.c/b),B/((L)b*b),x.c,x.d-n*(x.c/b)};};
  vector<Z>g1(m),g2(m),c1(m),c2(m);for(size_t i=0;i<m;i++){g1[i]=mm(mm(Y[i],zS),iv(Y[S[i]]));g2[i]=mm(mm(Y[i],zT),iv(Y[T[i]]));c1[i]=conj(g1[i]);c2[i]=conj(g2[i]);}
  string res;size_t best=0;for(int ll_:ls){l=ll_;for(U0=2;U0<l-1&&res.empty();U0++){int ui=(int)inv(U0,l);if(ui<U0)continue;pw.assign(l-1,1);for(int i=1;i<l-1;i++)pw[i]=pw[i-1]*U0%l;int de=((U0-ui)%l+l)%l,di=(int)inv(de,l);if((de*de+1)%l==0&&!getenv("DEGENERATE"))continue;/* N(u0)=0 : degenerate point, excluded by default */int N1=(de*de+1)%l;Sm={di,di,(l-di*N1%l)%l,(l-di)%l};
    M rg=rho(g),rh=rho(h);if(rg.a!=rh.a||rg.d!=rh.d){res=" ERRd";break;}int ka;if(rg.b&&rh.b)ka=rh.b*(int)inv(rg.b,l)%l;else if(rg.c&&rh.c)ka=rg.c*(int)inv(rh.c,l)%l;else continue;
    if((rg.b*ka-rh.b)%l||(rh.c*ka-rg.c)%l)continue;
    vector<M>a1(m),a2(m),b1(m),b2(m);for(size_t i=0;i<m;i++){a1[i]=ad(rho(g1[i]));a2[i]=ad(rho(g2[i]));b1[i]=rho(c1[i]);b2[i]=rho(c2[i]);}
    unordered_map<ll,int>K;vector<pair<int,M>>W;auto key=[&](int i,M x){M y={(l-x.a)%l,(l-x.b)%l,(l-x.c)%l,(l-x.d)%l};auto c=[&](const M&t){return ((ll)t.a*l+t.b)*l*l+(ll)t.c*l+t.d;};if(c(y)<c(x))x=y;ll k=(ll)i*l*l*l*l+c(x);auto r=K.emplace(k,(int)W.size());if(r.second)W.push_back({i,x});return r.first->second;};
    vector<int>S2,T2;key(0,M{1,0,0,ka});bool bg=false;for(size_t i=0;i<W.size();i++){auto w=W[i];S2.push_back(key(S[w.first],mu(mu(a1[w.first],w.second),b1[w.first])));T2.push_back(key(T[w.first],mu(mu(a2[w.first],w.second),b2[w.first])));if(W.size()>MAXS){bg=true;break;}}
    if(bg)continue;best=max(best,W.size());bool e2;if(!potential(S2,T2,g,ht,e2))res=" D"+to_string(l)+","+to_string(U0)+","+to_string(W.size());else if(e2)res=" ERR2";}
   if(!res.empty())break;}
  if(res.empty()){out+=" same"+to_string(best);break;}out+=res;}
 cout<<p<<" "<<q1<<" "<<q2<<" |"<<out<<endl;}}
