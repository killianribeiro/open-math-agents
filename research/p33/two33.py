# Prover 33: two-conic poor-case template, sharing exactly 2 points (q1, q2) of K1 (non-orthocentric).
# variant A: K1 = 11 pairs (m=22, no a*), K2 = through a,q1,q2 with partners of q1,q2 + 6 pairs (m=16,p=8): 220+112 = 332
# variant B: K1 = 11 pairs + a* (m=23), K2 = partners + 5 pairs + 1 free point (m=15,p=7): 231+91 = 322 (P17 shape)
import numpy as np, sys
sys.path.insert(0,'../p10'); sys.path.insert(0,'../p17')
import warnings; warnings.filterwarnings('ignore')
from build33 import conic_pts, conic_through2, evaluate

def buildA(par):
    h1 = complex(par[0], par[1]); w1 = np.exp(1j*par[2]); F1 = np.real(w1*h1**2)
    P1 = [conic_pts(w1, h1, F1, si) for si in par[3:14]]
    Y = [*P1, *[2*h1 - z for z in P1]]
    w2, h2, F2 = conic_through2(P1[0], P1[1], par[14])
    P2 = [conic_pts(w2, h2, F2, ti) for ti in par[15:21]]
    Y += [2*h2 - P1[0], 2*h2 - P1[1]] + P2 + [2*h2 - z for z in P2]
    return np.array([0, *Y])
NPAR = 21
def randpar(rng):
    return np.r_[rng.normal(size=2), rng.uniform(0, np.pi), rng.normal(scale=2, size=11), rng.uniform(0, np.pi), rng.normal(scale=2, size=6)]
if __name__ == '__main__':
    for seed in range(int(sys.argv[1])):
        rng = np.random.default_rng(seed); par = randpar(rng)
        X = buildA(par); evaluate(X, 'A seed %d' % seed)
        np.save('two33A_seed%d.npy' % seed, par)
