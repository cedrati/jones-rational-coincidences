// For each input line 'p q1 q2' : are g and h^tau in the same class of H tensor Q (note C, Theorem 9) ? Exact, integers only.
// Two orientations: q = q2 and q = 1/q2 mod p. Output: 'p q1 q2 | b,index:same' or 'DIFF' for each orientation tested.
// One 'same' is enough to say that the pair is NOT blocked, so the second orientation is then skipped.
// Option 'both': never skip (slower).   usage: ./obstruction [both] < pairs.txt > results.txt
#include <bits/stdc++.h>
using namespace std;typedef long long ll;typedef __int128 L;
struct Z{ll a,b,c,d;};
static ll md(L a,ll m){ll r=(ll)(a%m);return r<0?r+m:r;}
static ll eg(ll a,ll b,ll&x,ll&y){if(!b){x=a<0?-1:1;y=0;return a<0?-a:a;}ll u,v,g=eg(b,a%b,u,v);x=v;y=u-(a/b)*v;return g;}
struct C{ll A,B,D;bool operator==(const C&o)const{return A==o.A&&B==o.B&&D==o.D;}};struct Hh{size_t operator()(const C&k)const{return k.A*1000003ULL^k.B*0x9E3779B97F4A7C15ULL;}};
static C hnf(L a,L b,L c,L d){// left GL2 normal form, det>0
 while(c){L q=a/c;L t=a-q*c;a=c;c=t;t=b-q*d;b=d;d=t;}if(a<0){a=-a;b=-b;}if(d<0)d=-d;return {(ll)a,md(b,(ll)d),(ll)d};}
static ll inv(ll a,ll p){ll x,y;eg(md(a,p),p,x,y);return md(x,p);}
int main(int cc,char**z){bool both=cc>1&&string(z[1])=="both";ll LIM=100000000;string line;while(getline(cin,line)){ll p,q1,q2;stringstream(line)>>p>>q1>>q2;q1=md(q1,p);q2=md(q2,p);string out;
 int first=__gcd(llabs(q2-q1),p)>=__gcd(llabs(inv(q2,p)-q1),p)?0:1;bool done=false;for(int oo=0;oo<2&&!done;oo++){int o=oo?1-first:first;ll q=o?inv(q2,p):q2;ll d=inv(-q1,p);Z g={-q1,(-q1*d-1)/p,p,d};ll d2=d+q-q1;Z h={-q,(-q*d2-1)/p,p,d2};if((-q*d2-1)%p){out+=" ERR";continue;}
  ll n=-(q-q1),b=p,G=__gcd(llabs(n),b);n/=G;b/=G;Z ht={h.d,h.b,h.c,h.a};
  ll ix=b*b;{ll m=b;for(ll r=2;r*r<=m;r++)if(m%r==0){ix=ix/r*(r+1);while(m%r==0)m/=r;}if(m>1)ix=ix/m*(m+1);}
  if(b==1){out+=" b=1,1:same";done=!both;continue;}if(b>200)continue;if(ix>LIM){out+=" b="+to_string(b)+":big";continue;}
  unordered_map<C,int,Hh>id;id.reserve(ix*2);vector<C>v;auto get=[&](C k){auto r=id.emplace(k,(int)v.size());if(r.second)v.push_back(k);return r.first->second;};
  vector<int>S,T;get(hnf(b,n,0,b));for(size_t i=0;i<v.size();i++){C k=v[i];S.push_back(get(hnf(k.B,-(L)k.A,k.D,0)));T.push_back(get(hnf(k.A,(L)k.A+k.B,0,k.D)));}
  size_t m=v.size();if((ll)m!=ix){out+=" INDEXERR";continue;}vector<int>Ti(m);for(size_t i=0;i<m;i++)Ti[T[i]]=i;
  vector<ll>f(m,0);auto walk=[&](Z x,int s){int cur=0;ll a=x.a,B=x.b,c=x.c,D=x.d;auto tn=[&](ll k){for(;k>0;k--){f[cur]+=s;cur=T[cur];}for(;k<0;k++){cur=Ti[cur];f[cur]-=s;}};
   while(c){ll k=a/c;tn(k);a-=k*c;B-=k*D;f[cur]+=s;cur=S[cur];ll ta=a,tb=B;a=c;B=D;c=-ta;D=-tb;}tn(a*B);return cur==0;};
  if(!walk(g,1)||!walk(ht,-1)){out+=" NOTCLOSED";continue;}
  vector<int>F(m,-1);int nf=0;for(size_t i=0;i<m;i++)if(F[i]<0){int x=i;while(F[x]<0){F[x]=nf;x=T[x];}nf++;}
  vector<vector<int>>mem(nf);for(size_t i=0;i<m;i++)mem[F[i]].push_back(i);vector<ll>N(nf);vector<char>se(nf,0);vector<int>st={0};se[0]=1;bool good=true;
  while(!st.empty()&&good){int a=st.back();st.pop_back();for(int x:mem[a]){int y=S[x];if(y==x)continue;ll w=N[a]-(f[x]-f[y]);int B=F[y];if(!se[B]){se[B]=1;N[B]=w;st.push_back(B);}else if(N[B]!=w){good=false;break;}}}
  out+=" "+to_string(b)+","+to_string(md(n,b))+(good?":same":":DIFF");done=good&&!both;}
 {stringstream k(line);string a,b,c;k>>a>>b>>c;printf("%s %s %s |%s\n",a.c_str(),b.c_str(),c.c_str(),out.c_str());}fflush(stdout);}}
