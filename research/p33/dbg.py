import numpy as np, itertools, sys
sys.path.insert(0,'../p10'); sys.path.insert(0,'../p17')
from build33 import *
Y=np.load('b33_seed0.npy'); P=np.r_[0,1/np.conj(Y)]
n=len(P); bad=[]
for Q in itertools.combinations(range(n),4):
    a,b,c,d=P[list(Q)]; cr=(a-c)*(b-d)/((a-d)*(b-c))
    if abs(cr.imag)/abs(cr)<1e-9: bad.append(Q)
print(len(bad), bad[:20])
