"""Refute unconditional (A)/(B): greedily grow m path classes (round robin), one equation per step,
Gauss-Newton polish, keep general position of the 37 points. Reports class sizes, D, L."""
import sys, numpy as np, time
sys.path.insert(0,'../p17')
from lib import *
from build import polish, gp_margin, class_stats
n=36
seed=int(sys.argv[1]); K=int(sys.argv[2]); m=int(sys.argv[3]); gthr=float(sys.argv[4]) if len(sys.argv)>4 else 1e-6
rng=np.random.default_rng(seed)
Y=rng.uniform(0.7,1.4,n)*np.exp(2j*np.pi*rng.uniform(0,1,n))
I,J,rho=rho_pairs(Y)
idx={(int(i),int(j)):e for e,(i,j) in enumerate(zip(I,J))}
def eid(u,v): return idx[(min(u,v),max(u,v))]
# seeds: m edges with well separated rho
o=np.argsort(rho); picks=[int(o[int(len(o)*(c+1)/(m+1))]) for c in range(m)]
paths=[[int(I[e]),int(J[e])] for e in picks]
cE=[[e] for e in picks]
t0=time.time()
stuck=[False]*m
while not all(len(c)>=K or stuck[ci] for ci,c in enumerate(cE)) and time.time()-t0<1500:
    for ci in range(m):
        if len(cE[ci])>=K or stuck[ci]: continue
        rho=rho_pairs(Y)[2]; r0=rho[cE[ci][0]]
        P=paths[ci]; inP=set(P); usedE=set(e for c in cE for e in c)
        cands=[]
        for end,side in ((P[0],0),(P[-1],1)):
            for v in range(n):
                if v in inP: continue
                e=eid(end,v)
                if e in usedE: continue
                cands.append((abs(rho[e]-r0)/r0,e,v,side))
        cands.sort()
        ok=False
        for gap,e,v,side in cands[:25]:
            newE=[c if k!=ci else c+[e] for k,c in enumerate(cE)]
            Z,r=polish(Y,newE,I,J,iters=40)
            if r<1e-12 and min(gp_margin(Z))>gthr and np.abs(Z).max()<20:
                Y=Z; cE=newE; paths[ci]=([v]+P) if side==0 else (P+[v]); ok=True; break
        if not ok: stuck[ci]=True
    print('sizes',[len(c) for c in cE],'t',round(time.time()-t0),flush=True)
L=value(Y,1e-9,ret=True)
print('final sizes',[len(c) for c in cE],'L',L[0],'EX',L[1],'D',L[2],'big',sorted([k for k,d in L[3] if k>=13],reverse=True),'gp',gp_margin(Y),flush=True)
np.save('grow3_K%d_m%d_s%d.npy'%(K,m,seed),Y)
