// For every odd p in [P0,P1): knots up to mirror; counts candidate pairs allowed by
// note A (q+qb = +-(q'+qb') mod p) and by the exact invariants (sum of CF digits, q+qb exactly, Lambda).
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
ll inv(ll a,ll m){ll g=m,x=0,x1=1,a1=a;while(a1){ll t=g/a1;g-=t*a1;swap(g,a1);x-=t*x1;swap(x,x1);}return (x%m+m)%m;}
int sigma(ll p,ll q){ q%=p; if(q%2) q-=p; ll x=p,y=q; int s=0;
  while(y){ if(y<0){x=-x;y=-y;} ll num=x+y, den=2*y; ll m = num>=0? num/den : -((-num+den-1)/den);
    if(m==0){fprintf(stderr,"m=0\n");exit(1);} s+= (m>0?1:-1); ll r=2*m*y-x; x=y; y=r; }
  return -s;}
int main(int argc,char**argv){ ll P0=atoll(argv[1]),P1=atoll(argv[2]);
  ll totA=0,totE=0,totST=0,totT=0,knots=0;
  for(ll p=P0;p<P1;p+=2){ if(p<3) continue;
    map<ll,ll> gA; map<array<ll,3>,ll> gE; map<array<ll,2>,ll> gST; map<ll,ll> gT;
    for(ll q=1;q<p;q++){ if(__gcd(p,q)!=1) continue; ll qb=inv(q,p);
      ll rep=min(min(q,qb),min(p-q,p-qb)); if(rep!=q) continue; knots++;
      // CF of q/p : digits a1..an
      ll x=q,y=p; ll S=0,alt=0; int n=0; // q/p=[0;a1..]: x/y<1 ; first digit of p/q
      ll X=p,Y=q; while(Y){ ll a=X/Y; S+=a; alt+= (n%2==0? a:-a); n++; ll r=X%Y; X=Y; Y=r; }
      ll T=q+qb; ll Lam=alt-2-(n%2? 1:-1)-3*sigma(p,q);
      ll r=T%p; r=min(r,p-r); gA[r]++;
      array<ll,3> k1={S,T,Lam},k2={S,2*p-T,-Lam-2}; gE[min(k1,k2)]++;
      array<ll,2> s1={S,T},s2={S,2*p-T}; gST[min(s1,s2)]++;
      gT[min(T,2*p-T)]++;
    }
    ll a=0,e=0,st=0,t=0; for(auto&kv:gA)a+=kv.second*(kv.second-1)/2; for(auto&kv:gE)e+=kv.second*(kv.second-1)/2;
    for(auto&kv:gST)st+=kv.second*(kv.second-1)/2; for(auto&kv:gT)t+=kv.second*(kv.second-1)/2;
    totA+=a;totE+=e;totST+=st;totT+=t;
    if(argc>3) printf("%lld %lld %lld %lld %lld\n",p,a,t,st,e);
  }
  fprintf(stderr,"knots %lld  noteA %lld  T-exact %lld  (S,T) %lld  (S,T,Lambda) %lld\n",knots,totA,totT,totST,totE);
}
