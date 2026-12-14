"""Test of the tempting dichotomy claim 'a radius class of size >= 13 at a forces D_a <= 249':
start from a high-D configuration (inverted frame Y at the high-D vertex a), keep all its current classes as
constraints, and greedily grow one class (merge nearest-rho groups, degree <= 2) to size >= 13 by Gauss-Newton,
keeping general position. Report D_a along the way."""
import sys, numpy as np, time
sys.path.insert(0,'../p17')
from lib import *
from build import polish, gp_margin, class_stats, start_classes
TARGET=int(sys.argv[5]) if len(sys.argv)>5 else 13
Y=np.load(sys.argv[1]); seed=int(sys.argv[2]); tmax=float(sys.argv[3]); drop=float(sys.argv[4]) if len(sys.argv)>4 else 0.0
rng=np.random.default_rng(seed)
I,J,rho=rho_pairs(Y)
cE=[list(map(int,c)) for c in start_classes(Y)]
L0=value(Y,1e-9,ret=True); print('start L',L0[0],'EX',L0[1],'D',L0[2],'nclasses>=2',len(cE),flush=True)
# optionally drop a random fraction of existing constraints (to free dof)
if drop>0:
    keep=[c for c in cE if rng.random()>drop]; cE=keep
# seed class: random existing class
g=int(rng.integers(len(cE))); big=cE.pop(g)
t0=time.time(); fails=set()
while len(big)<TARGET and time.time()-t0<tmax:
    rho=rho_pairs(Y)[2]
    inC={e:ci for ci,c in enumerate(cE) for e in c}
    r0=np.mean(rho[big])
    order=np.argsort(np.abs(rho-r0)/r0)
    done=False
    for e in order[:400]:
        e=int(e)
        if e in big: continue
        grp=cE[inC[e]] if e in inC else [e]
        key=tuple(sorted(grp))
        if key in fails: continue
        M=big+grp
        if class_stats(M,I,J)[2]>2: fails.add(key); continue
        newE=[c for c in cE if c is not grp]+[M]
        Z,r=polish(Y,newE,I,J)
        if r<1e-12 and min(gp_margin(Z))>1e-7:
            Y=Z; big=M; cE=[c for c in cE if c is not grp]; done=True
            L=value(Y,1e-9,ret=True)
            print('big',len(big),'L',L[0],'EX',L[1],'D',L[2],'t',round(time.time()-t0),flush=True)
            break
        fails.add(key)
    if not done: print('stuck at',len(big)); break
np.save('grow_%d.npy'%seed,Y)
L=value(Y,1e-9,ret=True); print('final L',L[0],'EX',L[1],'D',L[2],'maxcls',max(k for k,d in L[3]),'gp',gp_margin(Y))
