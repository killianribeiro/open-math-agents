# Prover 33: template C + third conics K3 = H_{x z} through a K1-pair {x,x'} and a K2-pair {z,z'}
# (needs x + z = h1 + h2: 2 eqs, and x' in H_xz: 1 eq; gain +4 = (m=4,p=2) per K3), then single incidences.
import numpy as np, sys
from opt33 import build, Rm, check, cands, mcf
def resid(par, eqs):
    X = build(par); R = Rm(X); out = []
    h1 = complex(par[0], par[1]); h2 = (X[1] + X[2])/2
    for e in eqs:
        if e[0] == 'm':
            _, y, x, z = e; out.append(np.log(R[y, x]) - np.log(R[y, z]))
        else:
            _, ix, iz = e; d = X[ix] + X[iz] - h1 - h2; s = abs(h1) + abs(h2)
            out += [d.real/s, d.imag/s]
    return np.array(out)
def solve(par, eqs, iters=60):
    lam = 1e-3; f = resid(par, eqs)
    for it in range(iters):
        if np.abs(f).max() < 1e-13: break
        J = np.zeros((len(f), len(par)))
        for k in range(len(par)):
            dp = np.zeros_like(par); dp[k] = 1e-7*max(1, abs(par[k])); J[:, k] = (resid(par+dp, eqs) - f)/dp[k]
        while lam < 1e8:
            step = np.linalg.solve(J.T@J + lam*np.eye(len(par)), -J.T@f)
            p2 = par + step; f2 = resid(p2, eqs)
            if np.all(np.isfinite(f2)) and np.abs(f2).max() < np.abs(f).max():
                par, f = p2, f2; lam = max(lam/10, 1e-12); break
            lam *= 10
        else: break
    return par, np.abs(f).max()
def k3cands(par, used):
    X = build(par); h1 = complex(par[0], par[1]); h2 = (X[1]+X[2])/2
    out = []
    for i in range(2, 11):
        for ix, ixp in ((1+i, 12+i), (12+i, 1+i)):
            if ix in used: continue
            for j in range(7):
                for iz, izp in ((23+j, 30+j), (30+j, 23+j)):
                    if iz in used: continue
                    out.append((abs(X[ix]+X[iz]-h1-h2), ix, ixp, iz))
    out.sort(); return out[:60]
def accept(p2, D):
    L2, EX2, D2, det2, g2, X2 = check(p2)
    if D2 <= D or not (min(g2[0], g2[1]) >= 1e-7): return None
    b2, con2 = mcf(X2)
    if b2 > 12: return None
    return L2, EX2, D2, det2, g2, X2, b2
if __name__ == '__main__':
    seed = int(sys.argv[1]); rng = np.random.default_rng(seed)
    par = np.r_[rng.normal(size=2), rng.uniform(0, np.pi), rng.normal(scale=2, size=11), rng.normal(scale=2, size=7)]
    L, EX, D, det, g, X = check(par); print('seed', seed, 'start D', D, flush=True)
    eqs = []; used = set()
    for st in range(8):
        ok = False
        for _, ix, ixp, iz in k3cands(par, used):
            new = [('c', ix, iz), ('m', ixp, ix, iz)]
            p2, err = solve(par.copy(), eqs + new)
            if err > 1e-11: continue
            r = accept(p2, D)
            if r is None: continue
            L, EX, D, det, g, X, b = r; par = p2; eqs += new; used |= {ix, ixp, iz}; ok = True
            print(' K3 step', st, (ix, ixp, iz), 'D', D, 'L', L, 'mcf', b, 'gp %.2e %.2e' % g[:2], flush=True)
            np.save('opt33b_s%d.npy' % seed, 1/np.conj(X[1:])); break
        if not ok: print(' no K3 at step', st, flush=True); break
    for st in range(30):
        ok = False
        for c in cands(X, []):
            p2, err = solve(par.copy(), eqs + [('m',) + tuple(c)])
            if err > 1e-11: continue
            r = accept(p2, D)
            if r is None: continue
            L, EX, D, det, g, X, b = r; par = p2; eqs += [('m',) + tuple(c)]; ok = True
            print(' single step', st, c, 'D', D, 'L', L, 'mcf', b, 'gp %.2e %.2e' % g[:2], flush=True)
            np.save('opt33b_s%d.npy' % seed, 1/np.conj(X[1:])); break
        if not ok: print(' no single at step', st, flush=True); break
    print('FINAL seed', seed, 'D', D, flush=True)
