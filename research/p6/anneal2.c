
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define N 37
int idx[N][N][N]; int ntri=0; int tA[8000],tB[8000],tC[8000];
int col[8000];
static inline int T(int a,int b,int c){return idx[a][b][c];}
unsigned long long rs=88172645463325252ULL; static inline unsigned long long rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
int good5(int*p){int cs[10],k=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int l=j+1;l<5;l++)cs[k++]=col[T(p[i],p[j],p[l])];
 for(int i=0;i<10;i++)for(int j=i+1;j<10;j++)if(cs[i]==cs[j])return 0;return 1;}
int goodWith(int t){ /* count good 5-sets containing triangle t */
 int a=tA[t],b=tB[t],c=tC[t],cnt=0,p[5];p[0]=a;p[1]=b;p[2]=c;
 for(int x=0;x<N;x++){if(x==a||x==b||x==c)continue;for(int y=x+1;y<N;y++){if(y==a||y==b||y==c)continue;p[3]=x;p[4]=y;cnt+=good5(p);}}return cnt;}
int edgeok(int b,int c,int k){int n=0;for(int a=0;a<N;a++){if(a==b||a==c)continue;if(col[T(a,b,c)]==k)n++;}return n<=2;}
int main(int argc,char**argv){
 long iters=atol(argv[1]); double temp=atof(argv[2]); int init=atoi(argv[3]); rs+=atoi(argv[4]);
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++){int t=ntri++;tA[t]=a;tB[t]=b;tC[t]=c;
  int v[3]={a,b,c};for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int l=0;l<3;l++)if(i!=j&&j!=l&&i!=l)idx[v[i]][v[j]][v[l]]=t;
  if(init==0){int s=(a+b+c)%N;col[t]=s<N-s?s:N-s;} else col[t]=t+100;}
 long G=0;{int p[5];for(p[0]=0;p[0]<N;p[0]++)for(p[1]=p[0]+1;p[1]<N;p[1]++)for(p[2]=p[1]+1;p[2]<N;p[2]++)for(p[3]=p[2]+1;p[3]<N;p[3]++)for(p[4]=p[3]+1;p[4]<N;p[4]++)G+=good5(p);}
 fprintf(stderr,"init good5 %ld\n",G); long best=G;
 for(long it=0;it<iters;it++){
  int t=rnd()%ntri; int a=tA[t],b=tB[t],c=tC[t];
  /* candidate colour: colour of a random triangle sharing a vertex with t, or fresh */
  int k; { int p[5]; for(int tries=0;;tries++){ int u=0; while(u<5){int x=rnd()%N; int ok=1; for(int q=0;q<u;q++) if(p[q]==x) ok=0; if(ok) p[u++]=x;} if(good5(p)) break; }
   int i0=rnd()%5,i1,i2; do{i1=rnd()%5;}while(i1==i0); do{i2=rnd()%5;}while(i2==i0||i2==i1); t=T(p[i0],p[i1],p[i2]); a=tA[t];b=tB[t];c=tC[t];
   int j0,j1,j2; do{ j0=rnd()%5; j1=rnd()%5; j2=rnd()%5; }while(j0==j1||j1==j2||j0==j2|| T(p[j0],p[j1],p[j2])==t); k=col[T(p[j0],p[j1],p[j2])]; if(rnd()%20==0) k=100+ntri+(rnd()%20000);}
  int old=col[t]; if(k==old)continue;
  int before=goodWith(t); col[t]=k;
  if(!edgeok(a,b,k)||!edgeok(a,c,k)||!edgeok(b,c,k)){col[t]=old;continue;}
  int after=goodWith(t); int d=after-before;
  if(d<=0 || (temp>0 && exp(-d/temp)*4294967296.0 > (rnd()&0xffffffff))){G+=d; if(G<best){best=G;}}
  else col[t]=old;
  if(it%2000000==0)fprintf(stderr,"it %ld G %ld best %ld\n",it,G,best);
 }
 printf("final %ld best %ld\n",G,best);
 FILE*f=fopen(argv[5],"w");for(int t=0;t<ntri;t++)fprintf(f,"%d %d %d %d\n",tA[t],tB[t],tC[t],col[t]);fclose(f);
}