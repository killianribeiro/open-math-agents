import numpy as np, itertools, sys
from two33 import *
par=np.load('two33A_seed0.npy'); P=buildA(par)
n=len(P); bad=[]
for Q in itertools.combinations(range(n),4):
    a,b,c,d=P[list(Q)]; cr=(a-c)*(b-d)/((a-d)*(b-c))
    if abs(cr.imag)/abs(cr)<1e-9: bad.append(Q)
print(len(bad), bad[:20])
