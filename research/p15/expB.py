
import sys; sys.path.insert(0,'/workspace/p15-erdos827/research/p15')
from lib15 import *
seed=int(sys.argv[1]); smin=float(sys.argv[2]); rng=np.random.default_rng(seed)
for k in [int(a) for a in sys.argv[3:]]:
    for rep in range(2):
        T=hyper(k,13,rng)
        t=time.time()
        b=solveB(T,np.zeros(len(T),int),1,rng,starts=4,maxnfev=400,smin=smin)
        P,col,cyc,dmin=normgp(b[1])
        print('k',k,'T',len(T),'res %.1e bar %.1e col %.1e cyc %.1e dmin %.1e %.0fs'%(b[3],b[4],col,cyc,dmin,time.time()-t),flush=True)
        if b[3]<1e-10: np.save('B_k%d_s%d_r%d.npy'%(k,seed,rep),P)
