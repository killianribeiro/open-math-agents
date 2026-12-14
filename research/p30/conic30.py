# P30: which rectangular conics carry the mcf in the poor-valid D322 base, and what a single merge does to them
import numpy as np, sys, itertools, time
sys.path.insert(0, '/workspace/w20-erdos827/research/p17'); sys.path.insert(1, '/workspace/w20-erdos827/research/p10')
from lib import rho_pairs, classes, value, jac_rho
from build import polish, gp_margin
import t as T10
def conics(Y, tol=1e-8):
    X = np.concatenate([[0], 1/np.conj(Y)]); P = np.c_[X.real, X.imag]
    b, con = T10.mcf(P, tol)
    # recompute the conic point sets with >= 8 points
    Xr = P; n = len(Xr)
    V = np.c_[Xr[:,0]**2-Xr[:,1]**2, 2*Xr[:,0]*Xr[:,1], Xr[:,0], Xr[:,1], np.ones(n)]
    Vn = V/np.linalg.norm(V, axis=1, keepdims=True)
    Q = np.array(list(itertools.combinations(range(n), 4))); A = Vn[Q]; u, s, vt = np.linalg.svd(A)
    sets = {}
    for k in np.nonzero(s[:,-1] > 1e-9*s[:,0])[0]:
        on = tuple(np.nonzero(np.abs(Vn@vt[k,-1]) < tol)[0])
        if len(on) >= 8: sets[on] = sets.get(on, 0)+1
    return b, sorted(sets, key=len, reverse=True)[:4]
f = sys.argv[1]; Y = np.load(f)
b, S = conics(Y); print('base mcf', b, 'largest conic sets', [(len(s), s) for s in S], flush=True)
I, J, rho = rho_pairs(Y); cl = [list(map(int, c)) for c in classes(rho, 1e-9) if len(c) >= 2]
V = [set(I[c]) | set(J[c]) for c in cl]
pairs = sorted([(abs(np.log(rho[cl[a][0]]/rho[cl[b][0]])), a, b) for a in range(len(cl)) for b in range(a+1, len(cl)) if not V[a] & V[b]])
cnt = 0
for g, a, b2 in pairs[:int(sys.argv[2])]:
    newc = [c for i, c in enumerate(cl) if i not in (a, b2)] + [cl[a]+cl[b2]]
    Z, r = polish(Y, newc, I, J, iters=40)
    if r > 1e-11: continue
    gm = min(gp_margin(Z)); bb, SS = conics(Z)
    big = SS[0] if SS else ()
    newpts = sorted(set(big) - set(S[0])) if S else big
    print('merge', a, b2, 'sizes', len(cl[a]), len(cl[b2]), 'verts', sorted(V[a] | V[b2]), 'gp %.1e' % gm, 'mcf', bb, 'top conic', len(big), 'new on conic', newpts, 'same as base conic?', set(S[0]) <= set(big), flush=True)
