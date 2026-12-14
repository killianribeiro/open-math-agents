
import sys; sys.path.insert(0,'/workspace/p15-erdos827/research/p15')
from lib15 import *
seed=int(sys.argv[1]); lam=int(sys.argv[2]); rng=np.random.default_rng(seed)
for d in [int(a) for a in sys.argv[3:]]:
    for rep in range(4):
        T=hyperopt(d,lam,rng)
        t=time.time()
        nf,P,lr,col,cyc,dm=newton_mn(T,np.zeros(len(T),int),1,rng,starts=12)
        print('d',d,'lam',lam,'T',len(T),'res %.1e col %.1e cyc %.1e dmin %.1e %.0fs'%(nf,col,cyc,dm,time.time()-t),flush=True)
        if nf<1e-11 and cyc>1e-10: np.save('E_d%d_l%d_s%d_r%d.npy'%(d,lam,seed,rep),P)
