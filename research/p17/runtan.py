
import numpy as np, sys
from build import *
seed=int(sys.argv[1]); tm=float(sys.argv[2]); thr=float(sys.argv[3])
rng=np.random.default_rng(seed)
th=np.arange(36)*2*np.pi/36+rng.uniform(-0.08,0.08,36)
P=[]
for i in range(36):
    t1,t2=th[i],th[(i+1)%36]; d=(t2-t1)%(2*np.pi); P.append(np.exp(1j*(t1+d/2))/np.cos(d/2))
Y0=np.array(P)
C0=start_classes(Y0)
print('start',value(Y0,1e-9,ret=True)[:3],[len(c) for c in C0],'gp',gp_margin(Y0),flush=True)
Y,cE=build(seed,tm,gpthr=thr,Y0=Y0,C0=C0)
L=value(Y,1e-9,ret=True)
print('tangent cycle seed',seed,'-> L',L[0],'EX',L[1],'D',L[2],'gp',gp_margin(Y),'sizes',sorted([len(c) for c in cE],reverse=True)[:8],flush=True)
np.save('tan_%d.npy'%seed,Y)
