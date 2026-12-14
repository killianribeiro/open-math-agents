
import numpy as np, sys
sys.path.insert(0,'.')
from local import local
rng=np.random.default_rng(1)
# inverted plane: 36 tangent lines to circle radius 1 about 0, consecutive intersections -> class of size 36 (cycle)
th=np.sort(rng.uniform(0,2*np.pi,36)); 
# need consecutive gaps < pi; regenerate as jittered uniform
th=np.arange(36)*2*np.pi/36+rng.uniform(-0.05,0.05,36)
P=[]
for i in range(36):
    t1,t2=th[i],th[(i+1)%36]
    # intersection of tangents at angles t1,t2: r = 1/cos((t2-t1)/2) at angle (t1+t2)/2
    d=(t2-t1)%(2*np.pi); P.append(np.exp(1j*(t1+d/2))/np.cos(d/2))
P=np.array(P)
Xo=np.concatenate([[0],1/np.conj(P)])  # invert back (a=0)
L=local(Xo,1e-9)
print('vertex a:',L[0],' max other',max(l[3] for l in L[1:]))
