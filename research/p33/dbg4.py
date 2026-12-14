import numpy as np, sys
from opt33 import *
print('start', flush=True)
rng = np.random.default_rng(1)
par = np.r_[rng.normal(size=2), rng.uniform(0, np.pi), rng.normal(scale=2, size=11), rng.normal(scale=2, size=7)]
X = build(par); R = Rm(X)
print(np.isnan(R).sum(), R[1,:5])
print(len(cands(X, [])))
