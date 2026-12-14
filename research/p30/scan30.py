# scan all saved p30 configs: max-vertex L, D, N19, G = 18 N19 + 21 D, and mcf
import numpy as np, sys, glob
sys.path.insert(0, '/workspace/w20-erdos827/research/p17'); sys.path.insert(1, '/workspace/w20-erdos827/research/p10')
from lib import rho_pairs, classes
import t as T10, warnings; warnings.filterwarnings('ignore')
for f in sys.argv[1:]:
    Y = np.load(f); X = np.concatenate([[0], 1/np.conj(Y)])
    best = None
    for a in range(37):
        Z = [1/np.conj(X[k]-X[a]) for k in range(37) if k != a and abs(X[k]-X[a]) > 1e-12]
        Z = np.array(Z); I, J, rho = rho_pairs(Z); EX = D = N19 = 0
        for c in classes(rho, 1e-9):
            deg = {}
            for e in c: deg[I[e]] = deg.get(I[e], 0)+1; deg[J[e]] = deg.get(J[e], 0)+1
            D += sum(1 for v in deg.values() if v >= 2); EX += len(c)*max(0, len(c)-12)
            if len(c) >= 19: N19 += len(c)
        if best is None or EX+21*D > best[0]: best = (EX+21*D, EX, D, N19, 18*N19+21*D)
    mc = T10.mcf(np.c_[X.real, X.imag])[0]
    print('%-32s maxL %d EX %d D %d N19 %d G=18N19+21D %d  mcf %d' % ((f,) + best + (mc,)))
