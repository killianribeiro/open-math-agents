"""Refute the unconditional claim (A)/(B): build 36 inverted points Y (a = O) with THREE radius classes,
each a path with K edges (K>=19), in general position. Generic dof count: 3*(K-1) equations vs 70 dof."""
import sys, numpy as np
sys.path.insert(0,'../p17')
from lib import *
from build import polish, gp_margin
n=36
seed=int(sys.argv[1]); K=int(sys.argv[2]); m=int(sys.argv[3]) if len(sys.argv)>3 else 3
rng=np.random.default_rng(seed)
I,J,_=rho_pairs(np.exp(1j*np.arange(n)))
idx={(int(i),int(j)):e for e,(i,j) in enumerate(zip(I,J))}
def eid(u,v): return idx[(min(u,v),max(u,v))]
used=set(); cE=[]
for c in range(m):
    while True:
        perm=rng.permutation(n)[:K+1]
        es=[eid(perm[t],perm[t+1]) for t in range(K)]
        if not (set(es)&used): break
    used|=set(es); cE.append(es)
best=None
for trial in range(20):
    Y=rng.uniform(0.7,1.4,n)*np.exp(2j*np.pi*rng.uniform(0,1,n))
    Z,r=polish(Y,cE,I,J,iters=80)
    if r<1e-12:
        gm=gp_margin(Z); L=value(Z,1e-9,ret=True)
        big=sorted([k for k,d in L[3] if k>=13],reverse=True)
        print('trial',trial,'res',r,'gp',gm,'L',L[0],'EX',L[1],'D',L[2],'big',big,flush=True)
        if min(gm)>1e-7:
            np.save('three_K%d_m%d_s%d.npy'%(K,m,seed),Z); break
    else: print('trial',trial,'no conv',r,flush=True)
