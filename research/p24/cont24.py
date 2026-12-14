# P24: finite-step continuation (captures higher-order escapes) from the regular 36-gon for retention sets S
import numpy as np, sys, json, multiprocessing as mp
sys.path.insert(0,'../p17')
from fo24 import *
from lib import value
from build import polish, gp_margin
def families():
    F={}
    for L_ in (4,6,9,12,18): F['arcs%d_all'%L_]=[arc(s,0,L_) for s in range(1,18)]
    for L_ in (6,12,18): F['arcs%d_odd'%L_]=[arc(s,0,L_) for s in range(1,18,2)]
    F['odd9full']=[arc(s,0,36) for s in range(1,18,2)]
    F['full1_full3']=[arc(1,0,36),arc(3,0,36)]
    F['full1_full2']=[arc(1,0,36),arc(2,0,36)]
    F['even18gon']=[[E(2*t,2*t+s) for t in range(18)] for s in range(2,18,2)]
    F['full1_arc2_18']=[arc(1,0,36),arc(2,0,18)]
    F['arc1_30_arc2_30']=[arc(1,0,30),arc(2,0,30)]
    F['full1_arcs3_all']=[arc(1,0,36)]+[arc(s,0,3) for s in range(2,18)]
    F['full1_arcs6_odd']=[arc(1,0,36)]+[arc(s,0,6) for s in range(3,18,2)]
    return F
def job(args):
    name,S,seed=args
    rng=np.random.default_rng(seed)
    R=rows_for(S); N=nullspace(R); NT=nontriv(N)
    out=[]
    for t in (0.01,0.05,0.15,0.3):
        for rep in range(3):
            if NT.shape[1]>0 and rep<2: v=NT@rng.normal(size=NT.shape[1])
            else: v=rng.normal(size=72)
            v/=np.abs(v).max()
            Y=Y0+t*(v[0::2]+1j*v[1::2])
            Yp,res=polish(Y,[list(map(int,g)) for g in S],I,J,iters=60)
            if res>1e-11: out.append((t,rep,'nores',res));continue
            L,EX,D,det=value(Yp,1e-9,ret=True)
            col,cc=gp_margin(Yp)
            dist=np.abs(Yp-Y0).max()
            out.append((t,rep,int(L),int(EX),int(D),float(col),float(cc),float(dist)))
    return name,out
if __name__=='__main__':
    F=families()
    jobs=[(k,v,i) for i,(k,v) in enumerate(F.items())]
    with mp.Pool(int(sys.argv[1]) if len(sys.argv)>1 else 4) as p:
        for name,out in p.imap_unordered(job,jobs):
            gpok=[o for o in out if len(o)>4 and o[5]>1e-7 and o[6]>1e-7]
            best=max(gpok,key=lambda o:o[2]) if gpok else None
            print('==',name,' gp-valid best:',best,flush=True)
            for o in out: print('   ',o,flush=True)
