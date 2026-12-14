import numpy as np, sys
from opt33 import *
rng = np.random.default_rng(1)
par = np.r_[rng.normal(size=2), rng.uniform(0, np.pi), rng.normal(scale=2, size=11), rng.normal(scale=2, size=7)]
L, EX, D, det, g, X = check(par)
cs = cands(X, [])
for c in cs[:8]:
    p2, err = solve(par.copy(), [c])
    L2, EX2, D2, det2, g2, X2 = check(p2)
    print(c, 'err %.1e' % err, 'D', D2, 'gp %.1e %.1e' % g2[:2], 'res0 %.2e' % abs(resid(par,[c])[0]))
