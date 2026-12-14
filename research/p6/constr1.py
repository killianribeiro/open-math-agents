
import numpy as np, sys
sys.path.insert(0,'.')
from mtools import *
rng=np.random.default_rng(1)
# H1: u v = 1, 12 pairs; H2: u^2 - v^2 = c centred 0, 7 pairs sharing one pair with H1
c=0.7
# intersection of uv=1 and u^2-v^2=c: u^2 - 1/u^2 = c -> u^4 - c u^2 -1=0
u0=math.sqrt((c+math.sqrt(c*c+4))/2); shared=np.array([u0,1/u0])
ts=rng.uniform(0.3,3,11)
H1=[np.array([t,1/t]) for t in ts]+[shared]
# H2 param: u = sqrt(c) cosh s, v = sqrt(c) sinh s
ss=rng.uniform(-1.5,1.5,6)
H2=[np.array([math.sqrt(c)*math.cosh(s), math.sqrt(c)*math.sinh(s)]) for s in ss]
half=H1+H2
X=np.array(half+[-p for p in half]+[rng.uniform(-2,2,2)])
print(len(X),"M",M_of(X))
print("gp",gp_check(X))
print("maxcentrefree",maxcentrefree(X))
