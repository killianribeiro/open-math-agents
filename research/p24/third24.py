# P24: on the two-36-cycle gp solutions (nullity 5 = 3-dim nontrivial family), how long a THIRD class (arc of a
# polygon step class) can be added while staying in general position?
import numpy as np, sys
sys.path.insert(0,'../p17')
from fo24 import arc, I, J
from lib import value, rho_pairs, classes
from build import polish, gp_margin
for f,(s1,s2) in (('ex_13_0.npy',(1,3)),('ex_15_0.npy',(1,5))):
    Y=np.load(f)
    base=[arc(s1,0,36),arc(s2,0,36)]
    for s in [x for x in (3,5,7,9,11,13,15,17,2,4) if x not in (s1,s2)]:
        best=0
        for ell in range(2,13):
            ok=False
            for st in range(0,36,6):
                Z,r=polish(Y,base+[arc(s,st,ell)],I,J,iters=40)
                if r<1e-12:
                    gm=gp_margin(Z)
                    if min(gm)>1e-8: ok=True; L=value(Z,1e-9,ret=True)[:3]; break
            if ok: best=ell; bestL=L
            else: break
        print(f,'third class step',s,'max gp arc length',best, bestL if best else '',flush=True)
