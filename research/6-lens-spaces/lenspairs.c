#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static long g(long a,long b){while(b){long t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){int P=atoi(argv[1]);
 for(long p=3;p<P;p++){
  char*sq=calloc(p,1); long*inv=calloc(p,sizeof(long)); long*reps=malloc(p*sizeof(long)); int nr=0;
  for(long x=1;x<p;x++) if(g(x,p)==1){sq[x*x%p]=1; for(long y=1;y<p;y++) if(x*y%p==1){inv[x]=y;break;}}
  for(long x=1;x<p;x++) if(g(x,p)==1){long m=x; long c[3]={p-x,inv[x],p-inv[x]}; for(int i=0;i<3;i++) if(c[i]<m)m=c[i]; if(m==x) reps[nr++]=x;}
  long he=0,A=0,Ahe=0,Ano=0;
  for(int i=0;i<nr;i++)for(int j=i+1;j<nr;j++){long q=reps[i],r=reps[j];
    long qr=q*r%p; int h=sq[qr]||sq[p-qr];
    int a=((r-q+p)%p)*((qr+p-1)%p)%p==0 || ((p-r-q+2*p)%p)*((p-qr+p-1)%p)%p==0;
    he+=h; A+=a; Ahe+=a&&h; Ano+=a&&!h;}
  printf("%ld %d %ld %ld %ld %ld\n",p,nr,he,A,Ahe,Ano);
  free(sq);free(inv);free(reps);}
}
