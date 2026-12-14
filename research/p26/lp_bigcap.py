# max L = EX + 21 D over class profiles (sum k = 630, max(0,2k-36)<=d<=k) with at most B classes of size >= K and D <= Dcap
import numpy as np, sys
NEG=-10**9; E=630
def run(K,B,Dcap):
    Dm=Dcap
    dp=np.full((B+1,E+1,Dm+1),NEG,dtype=np.int64); dp[0,0,0]=0
    types=[(k,d,k*max(k-12,0)+21*d) for k in range(1,37) for d in range(max(0,2*k-36),k+1) if not(d==k and k<3) and d<=Dm]
    for e in range(1,E+1):
        for b in range(B+1):
            best=dp[b,e].copy()
            for (k,d,v) in types:
                if k>e: continue
                bb=b-1 if k>=K else b
                if bb<0: continue
                src=dp[bb,e-k]
                cand=np.full(Dm+1,NEG,dtype=np.int64); cand[d:]=src[:Dm+1-d]+v
                np.maximum(best,cand,out=best)
            dp[b,e]=best
    return int(dp[:,E,:].max())
for K,B,Dc in [(25,2,400),(25,2,334),(19,1,334),(19,1,400),(19,2,400),(13,1,612)]:
    m=run(K,B,Dc); print('K',K,'B',B,'Dcap',Dc,'maxL',m,'H3 closes' if m<=13481 else 'NOT enough',flush=True)
