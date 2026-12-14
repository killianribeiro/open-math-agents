# mp dps 40 Levenberg-Marquardt refinement of class equalities (+ optional mirror pairs), then verify30.analyse
import numpy as np, sys
import mpmath as mp
mp.mp.dps = 40
sys.path.insert(0, '/workspace/w20-erdos827/research/p17'); sys.path.insert(1, '/workspace/w20-erdos827/research/p30')
from lib import rho_pairs, classes
from verify30 import analyse
from mirror30 import mirror_pairs
f = sys.argv[1]; use_m = len(sys.argv) > 2 and sys.argv[2] == 'mirror'
Y = np.load(f); n = len(Y)
I, J, rho = rho_pairs(Y); cl = [c for c in classes(rho, 1e-9) if len(c) >= 2]
eqs = [(c[0], e) for c in cl for e in c[1:]]
prs = mirror_pairs(Y) if use_m else None
X = [mp.mpf(float(v)) for v in Y.real] + [mp.mpf(float(v)) for v in Y.imag]
def dist(X, i, j):
    px, py, qx, qy = X[i], X[n+i], X[j], X[n+j]
    return abs(px*qy-py*qx)/mp.sqrt((px-qx)**2+(py-qy)**2)
def Xp(X, k):
    if k == 0: return mp.mpc(0)
    return 1/mp.conj(mp.mpc(X[k-1], X[n+k-1]))
def F(X):
    if isinstance(X, (tuple, list)): X = list(X)
    elif not isinstance(X, np.ndarray) and hasattr(X, "tolist"): X = X.tolist()
    out = [dist(X, I[a], J[a]) - dist(X, I[b], J[b]) for a, b in eqs]
    if prs:
        s0 = Xp(X, prs[0][0]) + Xp(X, prs[0][1])
        for p, q in prs[1:]:
            d = Xp(X, p) + Xp(X, q) - s0; out += [d.real, d.imag]
    return mp.matrix(out)
cur = mp.norm(F(X))
lam = mp.mpf('1e-10')
for it in range(12):
    if cur < mp.mpf(10)**-34: break
    Fx = F(X)
    Jm = mp.matrix(2*n, 2*n) if False else None
    JF = mp.jacobian(lambda *a: F(list(a)), X)
    A = JF.T*JF; g = JF.T*Fx
    for k in range(2*n): A[k, k] += lam
    d = mp.lu_solve(A, -g)
    X2 = [X[k]+d[k] for k in range(2*n)]; n2 = mp.norm(F(X2))
    print('it', it, 'res', mp.nstr(cur, 4), '->', mp.nstr(n2, 4), 'lam', mp.nstr(lam, 2), flush=True)
    if n2 < cur: X, cur = X2, n2; lam /= 10
    else: lam *= 100
Y2 = np.array([float(X[k]) for k in range(n)]) + 1j*np.array([float(X[n+k]) for k in range(n)])
res, pts = analyse(X, n)
print(f, 'mp residual', mp.nstr(cur, 4), 'L', res['L'], 'EX', res['EX'], 'D', res['D'], 'sizes', res['sizes'][:8], 'spread', mp.nstr(res['spread'], 3), 'mingap', mp.nstr(res['mingap'], 3), 'GP', mp.nstr(res['mins'], 4), mp.nstr(res['minq'], 4))
with open(f.replace('.npy', '_mp40.txt'), 'w') as fh:
    fh.write('# a=0 (original frame); 37 points x_k = 1/conj(Y_k), 40 digits (row 0 = a)\n')
    for p in pts: fh.write(mp.nstr(p.real, 40) + ' ' + mp.nstr(p.imag, 40) + '\n')
if prs:
    S = sorted(set(k for pq in prs for k in pq))
    rows = [[p.real**2-p.imag**2, 2*p.real*p.imag, p.real, p.imag, 1] for p in [pts[k] for k in S[:4]]]
    A = mp.matrix([[r[1], r[2], r[3], r[4]] for r in rows]); b = mp.matrix([-r[0] for r in rows]); c = mp.lu_solve(A, b)
    coef = [1, c[0], c[1], c[2], c[3]]
    val = lambda p: sum(ci*v for ci, v in zip(coef, [p.real**2-p.imag**2, 2*p.real*p.imag, p.real, p.imag, 1]))
    on = [k for k in range(len(pts)) if abs(val(pts[k])) < mp.mpf(10)**-30]
    cen = (pts[prs[0][0]]+pts[prs[0][1]])/2
    npair = sum(1 for p, q in prs if abs(pts[p]+pts[q]-2*cen) < mp.mpf(10)**-30)
    print('mp conic: points on it', len(on), 'exact pairs', npair, '-> centre-free count', len(on)-npair)
