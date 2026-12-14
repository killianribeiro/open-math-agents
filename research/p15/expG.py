
import sys; sys.path.insert(0,'/workspace/p15-erdos827/research/p15')
from lib15 import *
seed=int(sys.argv[1]); mode=sys.argv[2]; rng=np.random.default_rng(seed)
t0=time.time()
while time.time()-t0<float(sys.argv[3]):
    if mode=='d6': T=hyperopt(6,1,rng); grp=np.zeros(len(T),int); ng=1
    elif mode=='d7': T=hyperopt(7,1,rng); grp=np.zeros(len(T),int); ng=1
    elif mode in ('5p1','5p2'):
        T=hyperopt(5,1,rng); grp=[0]*len(T); ng=1
        extra=1 if mode=='5p1' else 2
        for e in range(extra):
            v=0 if e==0 else 1  # second radius at dense vertex 0 (and 1): leaf-like 'two radii at a'
            others=[i for i in range(N) if i!=v]; rng.shuffle(others)
            for i in range(13): T.append(tuple(sorted((v,others[2*i],others[2*i+1])))); grp.append(ng)
            ng+=1
        grp=np.array(grp)
    nf,P,lr,col,cyc,dm=newton_mn(T,grp,ng,rng,starts=4)
    print(mode,'T',len(T),'res %.1e col %.1e cyc %.1e dmin %.1e'%(nf,col,cyc,dm),flush=True)
    if nf<1e-11 and cyc>1e-10 and col>1e-7: np.save('G_%s_s%d_%d.npy'%(mode,seed,int(time.time())),P)
