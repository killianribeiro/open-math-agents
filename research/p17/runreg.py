import numpy as np, sys
from build import *
eps=float(sys.argv[1]); seed=int(sys.argv[2]); thr=float(sys.argv[3]); tm=float(sys.argv[4])
rng=np.random.default_rng(seed)
Y0=np.exp(2j*np.pi*np.arange(36)/36)*(1+eps*rng.normal(size=36))*np.exp(1j*eps*rng.normal(size=36))
Y,cE=build(seed,tm,gpthr=thr,Y0=Y0,verbose=False)
L=value(Y,1e-9,ret=True)
print('eps',eps,'seed',seed,'thr',thr,'L',L[0],'EX',L[1],'D',L[2],'gp',gp_margin(Y),'ncls',len(cE),'sizes',sorted([len(c) for c in cE],reverse=True)[:10],flush=True)
np.save('reg_%g_%d.npy'%(eps,seed),Y)
