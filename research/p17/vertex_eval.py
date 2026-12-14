
import numpy as np, glob, sys
from lib import *
res=[]
for f in sorted(glob.glob('/workspace/p16-erdos827/research/p10/*.npy')):
    X=np.load(f)
    if len(X)!=37: continue
    best=None
    for a in range(37):
        Y=1/np.conj(np.delete(X,a)-X[a])
        L,EX,D,det=value(Y,1e-9,ret=True)
        if best is None or L>best[0]: best=(L,EX,D,a)
    print(f.split('/')[-1],'best vertex a=%d L=%d EX=%d D=%d'%(best[3],best[0],best[1],best[2]),flush=True)
