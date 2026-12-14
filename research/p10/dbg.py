
import sys; sys.path.insert(0,'/workspace/p10-erdos827/research/p10')
from greedy import *
X=np.load("best_cube.npy"); rng=np.random.default_rng(0)
L,M0=loss_remove(X); print("loss",sorted(L)[:6],M0)
r=int(np.argmin(L)); Y=np.delete(X,r); P,ang=pair_tables(Y)
C=candidates(Y,rng); g=gain_add(Y,P,ang,C); o=np.argsort(-g)
print("ncand",len(C),"top g",g[o[:10]])
for c in o[:5]:
    Z=np.r_[Y,C[c]]; print(g[c], fastM(Z)-fastM(Y), gpvals(Z)[:2])
