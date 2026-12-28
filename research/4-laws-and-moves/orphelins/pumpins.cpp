// insertion pumping: the given pair is t=0; u(t)=A B^t C, v(t)=A' B'^t C' with |B|=|B'|, tr B = tr B'.
// key: (len, trB@2pts, normalized E(1)@pt0, E(2)@pt0). Output candidate hits (to be checked exactly).
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 U;
const u64 P=(1ull<<61)-1; u64 mulm(u64 a,u64 b){U t=(U)a*b;u64 r=(u64)(t&P)+(u64)(t>>61);return r>=P?r-P:r;}
u64 addm(u64 a,u64 b){u64 r=a+b;return r>=P?r-P:r;}
struct M{u64 a,b,c,d;}; M mm(const M&x,const M&y){return {addm(mulm(x.a,y.a),mulm(x.b,y.c)),addm(mulm(x.a,y.b),mulm(x.b,y.d)),addm(mulm(x.c,y.a),mulm(x.d,y.c)),addm(mulm(x.c,y.b),mulm(x.d,y.d))};}
const u64 PT[2]={1234567890123ull,987654321987ull};
u64 pw(u64 b,long long e){u64 r=1;while(e){if(e&1)r=mulm(r,b);b=mulm(b,b);e>>=1;}return r;}
int MAXL;
vector<long long> pm(const vector<long long>&a,const vector<long long>&b){vector<long long>r(a.size()+b.size()-1,0);for(size_t i=0;i<a.size();i++)if(a[i])for(size_t j=0;j<b.size();j++)r[i+j]+=a[i]*b[j];return r;}
int lowdeg(const string&w){typedef vector<long long> V; V q={0,1},o={1},z={0}; V A=o,B=z,C=z,D=o;
 auto add=[](V x,V y){if(x.size()<y.size())swap(x,y);for(size_t i=0;i<y.size();i++)x[i]+=y[i];return x;};
 for(char ch:w){V nA,nB,nC,nD; if(ch=='R'){nA=pm(A,q);nB=add(A,B);nC=pm(C,q);nD=add(C,D);}else{nA=add(pm(A,q),pm(B,q));nB=B;nC=add(pm(C,q),pm(D,q));nD=D;}A=nA;B=nB;C=nC;D=nD;}
 V&E=w.back()=='L'?C:D;int k=0;while(E[k]==0)k++;return k;}
struct Bk{int len;u64 tr0,tr1;M m0;string s;};
vector<Bk> BL;
struct Key{int len;u64 t0,t1,h1,h2; bool operator<(const Key&o)const{return tie(len,t0,t1,h1,h2)<tie(o.len,o.t0,o.t1,o.h1,o.h2);} bool operator==(const Key&o)const{return !(*this<o)&&!(o<*this);} };
vector<pair<Key,pair<int,int>>> keys(const string&w,int low,u64&Sh){int n=w.size();M R={PT[0],1,0,1},L={PT[0],0,PT[0],1};
 vector<M>pre(n+1),suf(n+1);pre[0]={1,0,0,1};for(int i=0;i<n;i++)pre[i+1]=mm(pre[i],w[i]=='R'?R:L);suf[n]={1,0,0,1};for(int i=n-1;i>=0;i--)suf[i]=mm(w[i]=='R'?R:L,suf[i+1]);
 bool lastL=w.back()=='L'; u64 nl=pw(pw(PT[0],P-2),low); Sh=mulm(lastL?pre[n].c:pre[n].d,nl);
 vector<pair<Key,pair<int,int>>> out;
 for(int i=0;i<n;i++)for(int b=0;b<(int)BL.size();b++){const Bk&B=BL[b]; if(i==0&&B.s.find('L')==string::npos)continue;M X=mm(pre[i],B.m0);M Y=mm(X,suf[i]);M Z=mm(mm(X,B.m0),suf[i]);
   u64 h1=mulm(lastL?Y.c:Y.d,nl),h2=mulm(lastL?Z.c:Z.d,nl); out.push_back({Key{B.len,B.tr0,B.tr1,h1,h2},{i,b}});}
 sort(out.begin(),out.end(),[](auto&a,auto&b){return a.first<b.first;});return out;}
int main(int argc,char**argv){MAXL=atoi(argv[1]);
 for(int len=1;len<=MAXL;len++)for(int m=0;m<(1<<len);m++){string s;for(int k=0;k<len;k++)s+=((m>>k)&1)?'R':'L';
   Bk B;B.len=len;B.s=s;M X[2];for(int e=0;e<2;e++){M R={PT[e],1,0,1},L={PT[e],0,PT[e],1};X[e]={1,0,0,1};for(char c:s)X[e]=mm(X[e],c=='R'?R:L);}
   B.m0=X[0];B.tr0=addm(X[0].a,X[0].d);B.tr1=addm(X[1].a,X[1].d);BL.push_back(B);}
 int s,a,b,nu,nv;
 while(cin>>s>>a>>b>>nu>>nv){vector<int>num(nu+nv);vector<string>W(nu+nv);for(int i=0;i<nu+nv;i++)cin>>num[i]>>W[i];
  vector<vector<pair<Key,pair<int,int>>>>K(nu+nv);vector<u64>Sh(nu+nv);for(int i=0;i<nu+nv;i++)K[i]=keys(W[i],lowdeg(W[i]),Sh[i]);
  bool found=false;
  for(int x=0;x<nu&&!found;x++)for(int y=nu;y<nu+nv&&!found;y++){if(Sh[x]!=Sh[y])continue;
    auto&ku=K[x];auto&kv=K[y];size_t p=0,r=0;
    while(p<ku.size()&&r<kv.size()){if(ku[p].first<kv[r].first)p++;else if(kv[r].first<ku[p].first)r++;else{
       // skip trivial: same block same relative position? report anyway with blocks
       printf("%d %d %d %d %s %d %s %d %s %d %s\n",s,a,b,num[x],W[x].c_str(),ku[p].second.first,BL[ku[p].second.second].s.c_str(),num[y],W[y].c_str(),kv[r].second.first,BL[kv[r].second.second].s.c_str());found=true;break;}}
  }
  if(!found)printf("%d %d %d None\n",s,a,b);fflush(stdout);}}
