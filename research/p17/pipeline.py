
import numpy as np, sys, time
from build import *
import relocate
f=sys.argv[1]; rounds=int(sys.argv[2]); seed=int(sys.argv[3]); tag=sys.argv[4]
Y=np.load(f); best=value(Y,1e-9,ret=True); bestY=Y.copy()
print('start',best[:3],flush=True)
for r in range(rounds):
    Y,v=relocate.search(Y,0,150,5e-7,seed+r)
    print('round',r,'after relocate',v[:3],flush=True)
    C0=start_classes(Y)
    Y2,cE=build(seed+r,150,gpthr=1e-7,Y0=Y,C0=C0)
    v2=value(Y2,1e-9,ret=True)
    print('round',r,'after build',v2[:3],'gp',gp_margin(Y2),flush=True)
    if v2[0]>=v[0]: Y=Y2; v=v2
    if v[0]>best[0]: best=v; bestY=Y.copy(); np.save('pipe_%s.npy'%tag,bestY)
print('FINAL best',best[:3],flush=True)
