# P24: higher-order exploration of full-class retention sets near the 36-gon (many seeds), saving gp-valid solutions
import numpy as np, sys, multiprocessing as mp, time
sys.path.insert(0,'../p17')
from fo24 import *
from lib import value
from build import polish, gp_margin
SETS={'13':[1,3],'15':[1,5],'135':[1,3,5],'1357':[1,3,5,7],'odd':list(range(1,18,2)),'17_3':[3,17],'12':[1,2],'14':[1,4],'19':[1,9],'59':[5,9],'1_7':[1,7],'1_13':[1,13]}
def job(args):
    name,seed=args
    S=[arc(s,0,36) for s in SETS[name]]
    rng=np.random.default_rng(seed)
    R=rows_for(S); N=nullspace(R); NT=nontriv(N)
    best=None; res_=[]
    t0=time.time()
    while time.time()-t0<240:
        t=10**rng.uniform(-2.5,-0.7)
        v=NT@rng.normal(size=NT.shape[1]) if (NT.shape[1]>0 and rng.random()<0.7) else rng.normal(size=72)
        v/=np.abs(v).max()
        Y=Y0+t*(v[0::2]+1j*v[1::2])
        Yp,r=polish(Y,[list(map(int,g)) for g in S],I,J,iters=60)
        if r>1e-12: continue
        L,EX,D,det=value(Yp,1e-9,ret=True)
        col,cc=gp_margin(Yp)
        m=min(col,cc)
        res_.append((float(t),int(L),int(EX),int(D),float(col),float(cc)))
        if m>1e-9 and (best is None or (L,m)>(best[0],best[1])):
            best=(int(L),float(m),float(t)); np.save('ex_%s_%d.npy'%(name,seed),Yp)
    return name,seed,best,len(res_),sorted(res_,key=lambda o:-min(o[4],o[5]))[:3]
if __name__=='__main__':
    names=sys.argv[2].split(',')
    jobs=[(nm,s) for nm in names for s in range(int(sys.argv[3]))]
    with mp.Pool(int(sys.argv[1])) as p:
        for out in p.imap_unordered(job,jobs): print(out,flush=True)
