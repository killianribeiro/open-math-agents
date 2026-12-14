import numpy as np
from opt33b import *
rng = np.random.default_rng(1)
par = np.r_[rng.normal(size=2), rng.uniform(0, np.pi), rng.normal(scale=2, size=11), rng.normal(scale=2, size=7)]
for _, ix, ixp, iz in k3cands(par, set())[:5]:
    new = [('c', ix, iz), ('m', ixp, ix, iz)]
    p2, err = solve(par.copy(), new)
    L2, EX2, D2, det2, g2, X2 = check(p2)
    print((ix,ixp,iz), 'err %.1e' % err, 'D', D2, 'gp', g2[:2], flush=True)
