
import sys; sys.path.insert(0,'/workspace/p10-erdos827/research/p10')
from t import *
import random, itertools
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
def cube(d,v):
    return np.array([sum(e*vi for e,vi in zip(eps,v)) for eps in itertools.product([0,1],repeat=d)])
# d=5 cube (32) + 5 random
v=rng.normal(size=5)+1j*rng.normal(size=5)
X=np.r_[cube(5,v), rng.normal(size=5)+1j*rng.normal(size=5)]
print("cube5+5", fastM(X), gpvals(X)[:2]); sys.stdout.flush()
# d=6 cube, random 37-subset vs best greedy subset by fastM? just a few random subsets
v=rng.normal(size=6)+1j*rng.normal(size=6); C6=cube(6,v)
for t in range(3):
    idx=rng.choice(64,37,replace=False); X=C6[idx]; print("cube6 sub", fastM(X)); sys.stdout.flush()
# 3^3 grid {0,1,2}^3 projected (27) +10 random: has collinear triples (arith progressions) -> check
v=rng.normal(size=3)+1j*rng.normal(size=3)
G=np.array([sum(e*vi for e,vi in zip(eps,v)) for eps in itertools.product([0,1,2],repeat=3)])
X=np.r_[G,rng.normal(size=10)+1j*rng.normal(size=10)]
print("grid333+10",fastM(X),gpvals(X)[:2])
