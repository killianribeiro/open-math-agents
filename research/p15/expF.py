
import sys; sys.path.insert(0,'/workspace/p15-erdos827/research/p15')
from lib15 import *
seed=int(sys.argv[1]); rng=np.random.default_rng(seed)
for d in [int(a) for a in sys.argv[2:]]:
    for rep in range(3):
        T=hyperopt(d,2,rng)
        t=time.time()
        (res,P,col,cyc,dm),nq=solve_mirror(T,rng,starts=6)
        print('d',d,'T',len(T),'mirrorQ',nq,'res %.1e col %.1e cyc %.1e dmin %.1e %.0fs'%(res,col,cyc,dm,time.time()-t),flush=True)
        if res<1e-10 and cyc>1e-10: np.save('F_d%d_s%d_r%d.npy'%(d,seed,rep),P)
