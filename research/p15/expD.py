
import sys; sys.path.insert(0,'/workspace/p15-erdos827/research/p15')
from lib15 import *
seed=int(sys.argv[1]); mm=int(sys.argv[2]); rng=np.random.default_rng(seed)
for k in [int(a) for a in sys.argv[3:]]:
    for rep in range(3):
        T=hyper(k,13,rng,maxmult=mm,tries=30)
        if T is None: print('k',k,'nohyper'); continue
        t=time.time()
        nf,P,lr,col,cyc,dm=newton_mn(T,np.zeros(len(T),int),1,rng,starts=8)
        print('k',k,'T',len(T),'res %.1e col %.1e cyc %.1e dmin %.1e %.0fs'%(nf,col,cyc,dm,time.time()-t),flush=True)
        if nf<1e-11 and cyc>1e-10: np.save('D_k%d_m%d_s%d_r%d.npy'%(k,mm,seed,rep),P)
