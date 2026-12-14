
import sys; sys.path.insert(0,'/workspace/p15-erdos827/research/p15')
from lib15 import *
seed=int(sys.argv[1]); mode=sys.argv[2]; rng=np.random.default_rng(seed)
t0=time.time()
while time.time()-t0<float(sys.argv[3]):
    if mode.startswith('big'):   # d classes of size c, lam=1, one radius
        d,c=map(int,mode[3:].split('_'))
        T=hyperopt(d,1,rng,deg=c)
        nf,P,lr,col,cyc,dm=newton_mn(T,np.zeros(len(T),int),1,rng,starts=4)
        tag=''
    elif mode.startswith('hub'):  # one class of size c at vertex 0 whose link is a path b1..b_{c+1} (c-1 mirror pairs)
        c=int(mode[3:])
        o=list(rng.permutation(np.arange(1,N)))
        T=[tuple(sorted((0,int(o[i]),int(o[i+1])))) for i in range(c)]
        (nf,P,col,cyc,dm),nq=solve_mirror(T,rng,starts=4); tag='Q%d'%nq
    print(mode,tag,'T',len(T),'res %.1e col %.1e cyc %.1e dmin %.1e'%(nf,col,cyc,dm),flush=True)
    if nf<1e-11 and cyc>1e-10 and col>1e-7: np.save('H_%s_s%d_%d.npy'%(mode,seed,int(time.time())),P)
