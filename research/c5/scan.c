#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static const int A[64]={27,31,47,63,71,91,103,111,127,155,159,167,191,207,223,231,239,251,255,283,303,319,327,359,383,411,415,447,463,479,487,495,511,539,543,559,603,615,623,639,667,671,679,703,719,743,751,763,767,795,799,831,839,859,871,879,895,927,935,959,991,1007,1019,1023};
static const int B[30]={231,383,463,615,879,935,1019,1087,1231,1435,1647,1703,1787,1823,1855,2031,2203,2239,2351,2587,2591,2907,2975,3119,3143,3295,3559,3675,3911,4063};
static char inA[1024], inB[4096];
int main(int argc,char**argv){
  uint64_t lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10);
  long LIM=argc>3?atol(argv[3]):100000000;
  for(int i=0;i<64;i++)inA[A[i]]=1; for(int i=0;i<30;i++)inB[B[i]]=1;
  uint64_t start=lo - lo%12288; long maxm=-1; uint64_t worst=0, cnt=0;
  long hist[64]={0};
  // classes mod 12288 = lcm(4096,3)
  int cls[12288]; int nc=0;
  for(int r=0;r<12288;r++) if(inA[r%1024]&&!inB[r%4096]&&r%3!=2) cls[nc++]=r;
  fprintf(stderr,"classes mod 12288: %d\n",nc);
  for(uint64_t base=start; base<hi; base+=12288){
    for(int k=0;k<nc;k++){ uint64_t n=base+cls[k]; if(n<lo||n>=hi) continue;
      u128 x=((u128)3*n+1)/2; long E=0,O=0,m=0;
      while(!(17*E-27*O>=10)){ if(x&1){ if(x> (((u128)-1)/4)){fprintf(stderr,"overflow n=%llu\n",(unsigned long long)n);exit(2);} x=3*x+1;O++;} else {x>>=1;E++;} m++; if(m>LIM){printf("CANDIDATE n=%llu\n",(unsigned long long)n);break;} }
      cnt++; int b=0; long t=m; while(t){b++;t>>=1;} hist[b]++;
      if(m>maxm){maxm=m;worst=n; printf("record m=%ld n=%llu\n",m,(unsigned long long)n); fflush(stdout);}
    }
  }
  printf("DONE lo=%llu hi=%llu count=%llu maxm=%ld worst=%llu\n",(unsigned long long)lo,(unsigned long long)hi,(unsigned long long)cnt,maxm,(unsigned long long)worst);
  for(int b=0;b<64;b++) if(hist[b]) printf("hist m<2^%d: %ld\n",b,hist[b]);
  return 0;}
