// stdin: p q1 q2 ... (candidate classes). Checks equality of Jones polynomials (up to unit and mirror) at 2 points,
// then asks if each coincidence lies in a family: g = x0 T^d x1, g' = y0 T^d y1 with the same polynomial for all d.
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u;typedef __uint128_t U;static const u P=(1ULL<<61)-1;
static inline u mu(u a,u b){U x=(U)a*b;u r=(u)(x&P)+(u)(x>>61);return r>=P?r-P:r;}static inline u ad(u a,u b){u r=a+b;return r>=P?r-P:r;}static inline u ng(u a){return a?P-a:0;}
static u pw(u a,u e){u r=1;for(;e;e>>=1,a=mu(a,a))if(e&1)r=mu(r,a);return r;}static u inv(u a){return pw(a,P-2);}
struct M{u a,b,c,d;};static inline M mm(const M&x,const M&y){return {ad(mu(x.a,y.a),mu(x.b,y.c)),ad(mu(x.a,y.b),mu(x.b,y.d)),ad(mu(x.c,y.a),mu(x.d,y.c)),ad(mu(x.c,y.b),mu(x.d,y.d))};}
static M adj(const M&x){return {x.d,ng(x.b),ng(x.c),x.a};}// inverse, det 1
struct Pt{u x,xi;M E;M Z(long n)const{u t=n>=0?pw(x,n):pw(xi,-n);u s=n>=0?pw(xi,n):pw(x,-n);return {t,0,0,s};}}pt[2];
vector<long> seq(long p,long q){vector<long>a;int s=1;while(q){a.push_back(s*(p/q));long r=p%q;p=q;q=r;s=-s;}return a;}
struct K{vector<long>n;u m[2];set<array<u,2>>al;};
int RAD=4,EX=2;static vector<vector<long>> ball;// words y: list, 0-coded S as 9999, else T^k
static M word(const Pt&p,const vector<long>&n){M r=p.E;for(long k:n)r=mm(mm(r,p.Z(k)),p.E);return r;}
void fill(K&k){for(int i=0;i<2;i++){k.m[i]=word(pt[i],k.n).d;if(!k.m[i]){fputs("ZERO VALUE: change the evaluation points\n",stderr);exit(1);}}}
void cuts(K&k){vector<array<u,2>>all;size_t L=k.n.size();vector<array<vector<pair<M,M>>,1>>dummy;
 // prefixes: after j entries and part b of entry j+1
 M pre[2]={pt[0].E,pt[1].E};M full[2]={word(pt[0],k.n),word(pt[1],k.n)};
 u im[2]={inv(k.m[0]),inv(k.m[1])};
 for(size_t j=0;j<=L;j++){ long nn=j<L?k.n[j]:0;int st=nn>=0?1:-1;
   for(long b=0;;b+=st){M x[2];for(int i=0;i<2;i++)x[i]=mm(pre[i],pt[i].Z(b));
     for(auto&y:ball){array<u,2>r;bool ok=true;for(int i=0;i<2;i++){M l=x[i];for(long w:y)l=mm(l,w==9999?pt[i].E:pt[i].Z(w));M rr=mm(adj(l),full[i]);u a=mu(l.c,rr.b),d=mu(l.d,rr.d);if(!a||!d)ok=false;r[i]=mu(a,im[i]);}if(ok){k.al.insert(r);}}
     if(b==nn||labs(b)>200)break;}
   if(j<L)for(int i=0;i<2;i++)pre[i]=mm(mm(pre[i],pt[i].Z(nn)),pt[i].E);}}
bool same(const K&a,const K&b){long s=20;for(long x:a.n)s+=3*labs(x);for(long x:b.n)s+=3*labs(x);u r=mu(a.m[0],inv(b.m[0])),q=mu(a.m[1],inv(b.m[1]));u x=1,y=1,X=1,Y=1;for(long k=0;k<=s;k++){for(int g=0;g<2;g++){u v=g?ng(r):r,w=g?ng(q):q;if((v==x&&w==y)||(v==X&&w==Y))return true;}x=mu(x,pt[0].x);y=mu(y,pt[1].x);X=mu(X,pt[0].xi);Y=mu(Y,pt[1].xi);}return false;}
int main(int c,char**z){if(c>1)RAD=atoi(z[1]);if(c>2)EX=atoi(z[2]);u s[2]={1234567890123457ULL,998877665544331ULL};for(int i=0;i<2;i++){pt[i].x=s[i];pt[i].xi=inv(s[i]);u de=ad(s[i],ng(pt[i].xi)),di=inv(de);pt[i].E={di,1,ng(ad(mu(di,di),1)),ng(di)};}
 // ball of reduced words S T^e1 S T^e2 ... with |e|<=2, up to RAD letters S
 vector<vector<long>>cur={{}};ball=cur;for(int r=0;r<RAD;r++){vector<vector<long>>nx;for(auto&y:cur)for(long e=-EX;e<=EX;e++)if(e){auto w=y;w.push_back(9999);w.push_back(e);nx.push_back(w);}for(auto&w:nx)ball.push_back(w);cur=nx;}
 {auto b=ball;for(auto&w:b){auto v=w;v.push_back(9999);ball.push_back(v);}}
 string line;long pairs=0,classes=0,un=0;map<int,long>sz;while(getline(cin,line)){stringstream ss(line);long p,q;ss>>p;vector<long>Q;while(ss>>q)Q.push_back(q);
  vector<K>k(2*Q.size());for(size_t i=0;i<Q.size();i++){k[2*i].n=seq(p,Q[i]);k[2*i+1].n=k[2*i].n;for(long&x:k[2*i+1].n)x=-x;fill(k[2*i]);fill(k[2*i+1]);}
  size_t n=Q.size();vector<int>cl(n,-1);for(size_t i=0;i<n;i++)if(cl[i]<0){vector<size_t>C={i};vector<int>or_={0};for(size_t j=i+1;j<n;j++)if(cl[j]<0){int o=same(k[2*i],k[2*j])?0:same(k[2*i],k[2*j+1])?1:-1;if(o>=0){cl[j]=i;C.push_back(j);or_.push_back(o);}}
    if(C.size()<2)continue;classes++;sz[C.size()]++;pairs+=C.size()*(C.size()-1)/2;
    printf("%ld",p);for(size_t a=0;a<C.size();a++)printf(" %s%ld",or_[a]?"-":"",Q[C[a]]);puts("");
  }}
 fprintf(stderr,"classes %ld pairs %ld unexplained %ld sizes",classes,pairs,un);for(auto&x:sz)fprintf(stderr," %d:%ld",x.first,x.second);fputs("\n",stderr);}
