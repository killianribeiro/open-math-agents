import numpy as np, itertools
from opt33b import *
rng = np.random.default_rng(1)
par = np.r_[rng.normal(size=2), rng.uniform(0, np.pi), rng.normal(scale=2, size=11), rng.normal(scale=2, size=7)]
new = [('c', 7, 36), ('m', 18, 7, 36)]
p2, err = solve(par.copy(), new); P = build(p2)
bad=[]
for Q in itertools.combinations(range(len(P)),4):
    a,b,c,d=P[list(Q)]; cr=(a-c)*(b-d)/((a-d)*(b-c))
    if abs(cr.imag)/abs(cr)<1e-10: bad.append(Q)
print(bad)
