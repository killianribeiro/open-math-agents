# Prover 33: start from the two-conic template A' (K1: 11 pairs, m=22; K2 = H_{q1 q2}: q1<->q2 + 7 pairs, m=16)
# => D = 220 + 112 = 332 structurally, then greedily impose extra mirror incidences R(a,y,x)=R(a,y,z) with the
# 21 free template parameters (LM), accepting only if D increases, mcf <= 12 (poor) and gp margins stay > 1e-7.
import numpy as np, sys, time
sys.path.insert(0,'../p10'); sys.path.insert(0,'../p17')
import warnings; warnings.filterwarnings('ignore')
from lib import value
from t import mcf, gpvals
from build33 import conic_pts

def rectH(u, v):
    # H_{uv}: rect conic through 0 centred at (u+v)/2 ; Re(w (z-h)^2) = Re(w h^2) and = Re(w (u-h)^2)
    h = (u+v)/2; d1 = (0-h)**2; d2 = (u-h)**2; dd = d1 - d2
    w = 1j*np.conj(dd)/abs(dd)          # Re(w dd) = 0
    return w, h, np.real(w*h**2)

def build(par):
    h1 = complex(par[0], par[1]); w1 = np.exp(1j*par[2]); F1 = np.real(w1*h1**2)
    P1 = [conic_pts(w1, h1, F1, si) for si in par[3:14]]
    Y = [*P1, *[2*h1 - z for z in P1]]
    w2, h2, F2 = rectH(P1[0], P1[1])
    P2 = [conic_pts(w2, h2, F2, ti) for ti in par[14:21]]
    Y += P2 + [2*h2 - z for z in P2]
    return np.array([0, *Y])

def Rm(X):
    n = len(X); R = np.full((n, n), np.nan)
    for i in range(1, n):
        b = X[i]; c = X[1:]
        A_ = np.abs(b-c); B_ = np.abs(c); C_ = abs(b); ar = np.abs((np.conj(b)*c).imag)/2
        with np.errstate(all='ignore'): R[i, 1:] = A_*B_*C_/(4*ar)
        R[i, i] = np.nan
    return R

def resid(par, eqs):
    X = build(par); R = Rm(X)
    return np.array([np.log(R[y, x]) - np.log(R[y, z]) for y, x, z in eqs])

def solve(par, eqs, iters=50):
    lam = 1e-3
    f = resid(par, eqs)
    for it in range(iters):
        if np.abs(f).max() < 1e-13: return par, np.abs(f).max()
        J = np.zeros((len(f), len(par)))
        for k in range(len(par)):
            dp = np.zeros_like(par); dp[k] = 1e-7*max(1, abs(par[k]))
            J[:, k] = (resid(par+dp, eqs) - f)/dp[k]
        while lam < 1e8:
            step = np.linalg.solve(J.T@J + lam*np.eye(len(par)), -J.T@f)
            p2 = par + step; f2 = resid(p2, eqs)
            if np.all(np.isfinite(f2)) and np.abs(f2).max() < np.abs(f).max():
                par, f = p2, f2; lam = max(lam/10, 1e-12); break
            lam *= 10
        else: break
    return par, np.abs(f).max()

def check(par):
    X = build(par); Y = 1/np.conj(X[1:])
    L, EX, D, det = value(Y, 1e-9, ret=True)
    g = gpvals(X)
    return L, EX, D, det, g, X

def cands(X, eqs, k=200):
    R = Rm(X); out = []
    n = len(X)
    for y in range(1, n):
        r = R[y, 1:]; idx = np.argsort(r); rs = r[idx]
        gaps = np.diff(np.log(rs))
        ok = np.nonzero(gaps > 1e-8)[0]
        for j in ok[np.argsort(gaps[ok])[:12]]:
            out.append((gaps[j], y, idx[j]+1, idx[j+1]+1))
    out.sort()
    return [(y, x, z) for g, y, x, z in out[:k]]

if __name__ == '__main__':
    seed = int(sys.argv[1]); steps = int(sys.argv[2]) if len(sys.argv) > 2 else 25
    rng = np.random.default_rng(seed)
    par = np.r_[rng.normal(size=2), rng.uniform(0, np.pi), rng.normal(scale=2, size=11), rng.normal(scale=2, size=7)]
    L, EX, D, det, g, X = check(par); b, con = mcf(X)
    print('seed', seed, 'start D', D, 'L', L, 'mcf', b, 'gp %.2e %.2e' % g[:2], flush=True)
    eqs = []
    for st in range(steps):
        acc = False
        for c in cands(X, eqs):
            p2, err = solve(par.copy(), eqs + [c])
            if err > 1e-11: continue
            L2, EX2, D2, det2, g2, X2 = check(p2)
            if D2 <= D or not (min(g2[0], g2[1]) >= 1e-7): continue   # also rejects nan (coincident points)
            b2, con2 = mcf(X2)
            if b2 > 12: continue
            par, eqs, D, L, X = p2, eqs + [c], D2, L2, X2; acc = True
            print(' step', st, 'add', c, 'D', D, 'L', L2, 'EX', EX2, 'mcf', b2, 'gp %.2e %.2e' % g2[:2], 'cls', sorted([k for k, d in det2], reverse=True)[:5], flush=True)
            np.save('opt33_s%d.npy' % seed, 1/np.conj(X[1:])); np.save('opt33_s%d_par.npy' % seed, par)
            break
        if not acc: print(' no accept at step', st); break
    print('FINAL seed', seed, 'D', D, 'L', L, flush=True)
