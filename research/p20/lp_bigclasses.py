
import numpy as np
NEG=-10**9
E=630; Dm=612
def knap(types, maxcnt=None):
    # returns list over count c of arrays [e][d] (exactly c items if maxcnt else unbounded)
    if maxcnt is None:
        dp=np.full((E+1,Dm+1),NEG,dtype=np.int64); dp[0,0]=0
        for e in range(1,E+1):
            best=dp[e].copy()
            for (k,d,v) in types:
                if k>e: continue
                cand=np.full(Dm+1,NEG,dtype=np.int64); cand[d:]=dp[e-k][:Dm+1-d]+v
                np.maximum(best,cand,out=best)
            dp[e]=best
        return dp
    res=[]
    cur=np.full((E+1,Dm+1),NEG,dtype=np.int64); cur[0,0]=0; res.append(cur)
    for c in range(maxcnt):
        nxt=np.full((E+1,Dm+1),NEG,dtype=np.int64)
        for (k,d,v) in types:
            nxt[k:,d:]=np.maximum(nxt[k:,d:],cur[:E+1-k,:Dm+1-d]+v)
        res.append(nxt); cur=nxt
    return res
def T(lo,hi):
    t=[]
    for k in range(lo,hi+1):
        for d in range(max(0,2*k-36),k+1):
            if d==k and k<3: continue
            t.append((k,d,k*max(k-12,0)+21*d))
    return t
for K in [19,25,30]:
    S=knap(T(1,K-1))
    B=knap(T(K,36),maxcnt=17)
    for cap in [334,400,462]:
        need=None
        for m in range(18):
            if m>=len(B): break
            best=NEG
            Bm=B[m]
            for e in range(E+1):
                # combine S[E-e] and Bm[e] with d1+d2<=cap
                s=np.maximum.accumulate(S[E-e][:cap+1]); b=Bm[e][:cap+1]
                if b.max()<0: continue
                val=(b+s[::-1]).max()
                best=max(best,val)
            if best>=13482: need=m; break
        print('K',K,'Dcap',cap,'min #classes with k>=K for failure:',need,flush=True)
