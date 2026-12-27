// Rational (2-bridge) knots S(p,q), p odd in [p0,p1): pairs with the same Jones polynomial up to mirror image.
// Value of <K>(A)<K>(1/A) modulo 2^61-1 at 2 points: invariant by units and mirror. Candidates are printed as p q1 q2 ...
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u;typedef __uint128_t U;
static const u P=(1ULL<<61)-1;
static inline u mu(u a,u b){U x=(U)a*b;u r=(u)(x&P)+(u)(x>>61);return r>=P?r-P:r;}
static inline u ad(u a,u b){u r=a+b;return r>=P?r-P:r;}static inline u ng(u a){return a?P-a:0;}
static u pw(u a,u e){u r=1;for(;e;e>>=1,a=mu(a,a))if(e&1)r=mu(r,a);return r;}
static u *F[4],*G[4],DE[4];// 4 = two points and their inverses; F=A^n, G=g_n
typedef struct{u h;unsigned q;}E;static int cmp(const void*a,const void*b){const E*x=a,*y=b;return x->h<y->h?-1:x->h>y->h?1:x->q<y->q?-1:1;}
static u val(unsigned p,unsigned q){unsigned a[64];int n=0;while(q){a[n++]=p/q;unsigned r=p%q;p=q;q=r;}
 u f[4],g[4];for(int i=0;i<4;i++)f[i]=F[i][a[n-1]],g[i]=G[i][a[n-1]];
 for(int j=n-2;j>=0;j--){u nf[4],ng_[4];for(int i=0;i<4;i++){u rf=g[i^1],rg=f[i^1];u x=F[i][a[j]],y=G[i][a[j]];nf[i]=mu(x,rf);ng_[i]=ad(ad(mu(x,rg),mu(y,rf)),mu(DE[i],mu(y,rg)));}for(int i=0;i<4;i++)f[i]=nf[i],g[i]=ng_[i];}
 u v[4];for(int i=0;i<4;i++)v[i]=ad(mu(f[i],DE[i]),g[i]);return mu(v[0],v[1])*0x9E3779B97F4A7C15ull^mu(v[2],v[3]);}
int main(int c,char**z){unsigned p0=atoi(z[1])|1,p1=atoi(z[2]);u A[4];A[0]=123456789123457ULL;A[1]=pw(A[0],P-2);A[2]=987654321987651ULL;A[3]=pw(A[2],P-2);
 for(int i=0;i<4;i++){u a=A[i],b=A[i^1];DE[i]=ng(ad(mu(a,a),mu(b,b)));F[i]=malloc(8*(p1+2));G[i]=malloc(8*(p1+2));F[i][0]=1;G[i][0]=0;for(unsigned n=0;n<=p1;n++){F[i][n+1]=mu(F[i][n],a);G[i][n+1]=ad(ad(mu(F[i][n],b),mu(G[i][n],a)),mu(DE[i],mu(G[i][n],b)));}}
 E*e=malloc(sizeof(E)*(p1+2));int*iv=malloc(4*(p1+2));long kn=0;
 for(unsigned p=p0;p<p1;p+=2){long m=0;for(unsigned q=1;q<p;q++){long long s=0,t=1,r=p,x=q;while(x){long long k=r/x,w=r-k*x;r=x;x=w;w=s-k*t;s=t;t=w;}if(r!=1){continue;}unsigned qi=(unsigned)((s%(long long)p+p)%p);
   unsigned a=p-q,b=p-qi;unsigned mn=q;if(qi<mn)mn=qi;if(a<mn)mn=a;if(b<mn)mn=b;if(q!=mn)continue;e[m].q=q;e[m++].h=val(p,q);}
  kn+=m;qsort(e,m,sizeof(E),cmp);for(long i=0;i<m;){long j=i+1;while(j<m&&e[j].h==e[i].h)j++;if(j-i>1){printf("%u",p);for(long k=i;k<j;k++)printf(" %u",e[k].q);puts("");}i=j;}fflush(stdout);}
 fprintf(stderr,"knots up to mirror %ld\n",kn);}
