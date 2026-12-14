
// SA: maximize #parallelograms = sum_s C(r_s,2) over n-subsets of a box in Z^d with no 3 collinear.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define MAXD 10
int d,n,N; int dims[MAXD]; int vals[MAXD][16]; int maxv[MAXD]; int (*P)[MAXD]; int *key; int K;
int *cnt; int *in; int *X;
static unsigned long long rs=88172645463325252ULL;
static inline unsigned long long rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static inline double urand(){return (rnd()>>11)*(1.0/9007199254740992.0);}
int sumkey(int a,int b){int k=0,m=1;for(int i=0;i<d;i++){k+=(P[a][i]+P[b][i])*m;m*=2*maxv[i]+1;}return k;}
int coll(int a,int b,int c){ // collinear in Z^d?
  int u[MAXD],v[MAXD];for(int i=0;i<d;i++){u[i]=P[b][i]-P[a][i];v[i]=P[c][i]-P[a][i];}
  for(int i=0;i<d;i++)for(int j=i+1;j<d;j++) if(u[i]*v[j]-u[j]*v[i]) return 0; return 1;}
int *SK; // pair sum key table N*N
int ok_add(int c,int skip){ // can add c to X without collinear (ignoring X[skip])
  for(int i=0;i<n;i++){ if(i==skip) continue; for(int j=i+1;j<n;j++){ if(j==skip) continue; if(coll(X[i],X[j],c)) return 0;}} return 1;}
int main(int argc,char**argv){
  n=atoi(argv[1]); long iters=atol(argv[2]); double T0=atof(argv[3]); rs^=atol(argv[4])*2654435761ULL; d=argc-5;
  N=1;for(int i=0;i<d;i++){char*s=argv[5+i];int c=0;maxv[i]=0;while(*s){vals[i][c]=strtol(s,&s,10);if(vals[i][c]>maxv[i])maxv[i]=vals[i][c];c++;if(*s==',')s++;}dims[i]=c;N*=dims[i];}
  P=malloc(sizeof(int)*MAXD*N);
  for(int v=0;v<N;v++){int t=v;for(int i=0;i<d;i++){P[v][i]=vals[i][t%dims[i]];t/=dims[i];}}
  K=1;for(int i=0;i<d;i++)K*=2*maxv[i]+1;
  SK=malloc(sizeof(int)*N*N); for(int a=0;a<N;a++)for(int b=0;b<N;b++)SK[a*N+b]=sumkey(a,b);
  cnt=calloc(K,sizeof(int)); in=calloc(N,sizeof(int)); X=malloc(sizeof(int)*n);
  // greedy random init
  int m=0; int tries=0;
  while(m<n){int c=rnd()%N; if(in[c]) continue; int good=1; for(int i=0;i<m&&good;i++)for(int j=i+1;j<m;j++) if(coll(X[i],X[j],c)){good=0;break;}
    if(good){X[m++]=c;in[c]=1;} if(++tries>10000000){printf("init fail\n");return 1;}}
  long cur=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int k=SK[X[i]*N+X[j]]; cur+=cnt[k]; cnt[k]++;}
  long best=cur; int *B=malloc(sizeof(int)*n); memcpy(B,X,sizeof(int)*n);
  for(long it=0;it<iters;it++){
    double T=T0*(1.0-(double)it/iters)+0.01;
    int i=rnd()%n; int c=rnd()%N; if(in[c]) continue;
    int o=X[i];
    // delta: remove o
    long dl=0;
    for(int j=0;j<n;j++){ if(j==i) continue; int k=SK[o*N+X[j]]; cnt[k]--; dl-=cnt[k]; }
    for(int j=0;j<n;j++){ if(j==i) continue; int k=SK[c*N+X[j]]; dl+=cnt[k]; cnt[k]++; }
    int acc = (dl>=0 || urand()<exp(dl/T));
    if(acc && !ok_add(c,i)) acc=0;
    if(acc){ X[i]=c; in[o]=0; in[c]=1; cur+=dl; if(cur>best){best=cur;memcpy(B,X,sizeof(int)*n);} }
    else { for(int j=0;j<n;j++){ if(j==i) continue; int k=SK[c*N+X[j]]; cnt[k]--; } for(int j=0;j<n;j++){ if(j==i) continue; int k=SK[o*N+X[j]]; cnt[k]++; } }
  }
  printf("%ld\n",best); for(int i=0;i<n;i++){printf("(");for(int t=0;t<d;t++)printf("%d%s",P[B[i]][t],t<d-1?",":"");printf(")%s",i<n-1?" ":"\n");}
  return 0;}
