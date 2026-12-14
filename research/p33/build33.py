# Prover 33: direct two-conic poor-case construction at a = 0 (original frame).
# K1: rect conic through a, centre h1, 11 symmetric pairs + a* = 2h1 (23 points of Y, centre-free 12 = cap).
# K2: the rect conic through a, q1, q2, q3 (three K1 points), carrying the partners 2h2 - qi and 5 more pairs
#     (13 new points) -> m = 16, p = 8, contribution 8*14 = 112.  Expected D >= 231 + 112 = 343.
import numpy as np, sys
sys.path.insert(0,'../p10'); sys.path.insert(0,'../p17')
import warnings; warnings.filterwarnings('ignore')
from lib import value
from t import mcf, gpvals

def conic_pts(w, h, F, s):
    return h + np.sqrt((F + 1j*s)/w)

def conic_through2(u, v, th):
    # rect conics through 0,u,v: Re(w z^2) + Re(conj(g) z) = 0 i.e. A(x^2-y^2)+2Bxy+Dx+Ey = 0 ; 1-param pencil, pick by angle th
    R = np.array([[u.real**2-u.imag**2, 2*u.real*u.imag, u.real, u.imag],[v.real**2-v.imag**2, 2*v.real*v.imag, v.real, v.imag]])
    N = np.linalg.svd(R)[2][2:]          # 2-dim nullspace
    c = np.cos(th)*N[0] + np.sin(th)*N[1]
    A,B,D,E = c; F = 0.0
    h = complex(-(A*D+B*E), A*E-B*D)/(2*(A*A+B*B)); w = A - 1j*B
    return w, h, np.real(w*h**2)

def conic_through(pts):
    R = np.c_[np.real(pts), np.imag(pts)]
    V = np.c_[R[:,0]**2-R[:,1]**2, 2*R[:,0]*R[:,1], R[:,0], R[:,1], np.ones(len(R))]
    c = np.linalg.svd(V)[2][-1]
    A,B,D,E,F = c
    h = complex(-(A*D+B*E), A*E-B*D)/(2*(A*A+B*B))
    w = A - 1j*B   # A(x^2-y^2)+2Bxy = Re((A-iB) z^2)
    Fp = np.real(w*(0-h)**2)
    return w, h, Fp

def ortho0(u, v):
    # orthocentre of triangle 0,u,v: h.u = u.v, h.v = u.v
    M = np.array([[u.real, u.imag],[v.real, v.imag]]); d = (np.conj(u)*v).real
    x = np.linalg.solve(M, [d, d]); return complex(x[0], x[1])

def build(par, qidx=(0,1,2)):
    # par: [h1(2), th1, s1..s11, th2 unused, t1..t5]
    h1 = complex(par[0], par[1]); w1 = np.exp(1j*par[2]); F1 = np.real(w1*h1**2)
    s = par[3:14]
    P1 = [conic_pts(w1, h1, F1, si) for si in s]
    P1[2] = ortho0(P1[0], P1[1])   # automatically on K1 (rect conic through a triangle contains its orthocentre)
    Y = [*P1, *[2*h1 - z for z in P1], 2*h1]
    q = [P1[i] for i in qidx]
    w2, h2, F2 = conic_through2(q[0], q[1], par[14])
    t = par[14:19]
    P2 = [conic_pts(w2, h2, F2, ti) for ti in t]
    Y += [2*h2 - z for z in q] + P2 + [2*h2 - z for z in P2]
    return np.array([0, *Y])

def evaluate(X, tag=''):
    Y = 1/np.conj(X[1:])
    L, EX, D, det = value(Y, 1e-9, ret=True)
    g = gpvals(X); b, con = mcf(X)
    cl = sorted([k for k, d in det], reverse=True)[:6]
    print(tag, 'L', L, 'EX', EX, 'D', D, 'classes', cl, 'gp %.2e %.2e' % g[:2], 'mcf', b, 'conics', con[:4], flush=True)
    return D, b, g

if __name__ == '__main__':
    best = None
    for seed in range(int(sys.argv[1]) if len(sys.argv) > 1 else 5):
        rng = np.random.default_rng(seed)
        par = np.r_[rng.normal(size=2), rng.uniform(0, np.pi), rng.normal(scale=2, size=11), 0, rng.normal(scale=2, size=5)]
        X = build(par)
        D, b, g = evaluate(X, 'seed %d' % seed)
        np.save('b33_seed%d.npy' % seed, 1/np.conj(X[1:]))
