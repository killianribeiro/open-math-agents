
import numpy as np
NEG=-10**9
E=630; Dm=612
dp=np.full((E+1,Dm+1),NEG,dtype=np.int64); dp[0,0]=0
types=[]
for k in range(1,37):
    for d in range(max(0,2*k-36),k+1):
        if d==k and k<3: continue
        types.append((k,d,k*max(k-12,0)+21*d))
# unbounded knapsack: iterate e ascending
for e in range(1,E+1):
    best=dp[e].copy()
    for (k,d,v) in types:
        if k>e: continue
        src=dp[e-k]
        cand=np.full(Dm+1,NEG,dtype=np.int64)
        cand[d:]=src[:Dm+1-d]+v
        np.maximum(best,cand,out=best)
    dp[e]=best
row=dp[E]
# max L with D<=Dcap
cum=np.maximum.accumulate(row)
for cap in [200,248,249,250,260,300,334,400,462,500,560,600,612]:
    print(cap,cum[cap])
print('Dmin for failure', int(np.argmax(cum>=13482)))
