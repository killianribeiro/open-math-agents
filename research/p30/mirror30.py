# P30: poor-case obstruction test. Base (poor-valid D322) has a 24-point rectangular conic through a with 12 centre-symmetric
# pairs (mcf = 24-12 = 12). Every merge keeps the 24 points on the conic but breaks a pair (mcf 13).
# Here: impose merge + ALL 12 mirror pairs (common midpoint) explicitly and see whether Newton can satisfy both.
import numpy as np, sys, itertools
sys.path.insert(0, '/workspace/w20-erdos827/research/p17'); sys.path.insert(1, '/workspace/w20-erdos827/research/p10')
from lib import rho_pairs, classes, value, jac_rho
from build import polish, gp_margin, eqs_res_jac
import t as T10
def Xof(Y): return np.concatenate([[0], 1/np.conj(Y)])
def mirror_pairs(Y, tol=1e-7):
    X = Xof(Y); best = None
    for i, j in itertools.combinations(range(24), 2):
        c = (X[i]+X[j])/2; used = set(); prs = []
        for p, q in itertools.combinations(range(24), 2):
            if p in used or q in used: continue
            if abs(X[p]+X[q]-2*c) < tol*max(1, abs(X).max()): prs.append((p, q)); used |= {p, q}
        if best is None or len(prs) > len(best): best = prs
        if len(best) == 12: break
    return best
def mres(Y, prs):
    # residuals: (X_p+X_q) - (X_p0+X_q0) for pairs 1..; Jacobian wrt interleaved (u0,v0,u1,v1,...) of Y
    X = Xof(Y); n = len(Y); p0, q0 = prs[0]; R = []; A = []
    def dX(k):  # 2x(2n) block for point k of X (k>=1 -> Y[k-1]); a (k=0) is fixed at 0
        M = np.zeros((2, 2*n))
        if k == 0: return M
        u, v = Y[k-1].real, Y[k-1].imag; r4 = (u*u+v*v)**2
        M[0, 2*(k-1)] = (v*v-u*u)/r4; M[0, 2*(k-1)+1] = -2*u*v/r4
        M[1, 2*(k-1)] = -2*u*v/r4;    M[1, 2*(k-1)+1] = (u*u-v*v)/r4
        return M
    base = dX(p0)+dX(q0); s0 = X[p0]+X[q0]
    for p, q in prs[1:]:
        d = X[p]+X[q]-s0; R += [d.real, d.imag]; B = dX(p)+dX(q)-base; A += [B[0], B[1]]
    return np.array(R), np.array(A)
def solve(Y, cls_, prs, I, J, iters=40):
    for it in range(iters):
        r1, A1 = eqs_res_jac(Y, cls_, I, J, None); r2, A2 = mres(Y, prs)
        R = np.r_[r1, r2]; A = np.vstack([A1, A2]); nr = np.abs(R).max()
        if nr < 1e-12: return Y, nr
        d = np.linalg.lstsq(A, -R, rcond=1e-10)[0]; t = 1.0
        while t > 1e-3:
            Z = Y + t*(d[0::2]+1j*d[1::2]); q1, _ = eqs_res_jac(Z, cls_, I, J, None); q2, _ = mres(Z, prs)
            if np.abs(np.r_[q1, q2]).max() < nr*(1-0.3*t): break
            t /= 2
        Y = Z
    return Y, nr
if __name__ == '__main__':
    Y = np.load(sys.argv[1]); I, J, rho = rho_pairs(Y)
    cl = [list(map(int, c)) for c in classes(rho, 1e-9) if len(c) >= 2]
    prs = mirror_pairs(Y); print('mirror pairs', len(prs), prs, flush=True)
    r1, A1 = eqs_res_jac(Y, cl, I, J, None); r2, A2 = mres(Y, prs)
    def nul(A): s = np.linalg.svd(A, compute_uv=False); return 72-(s > 1e-8*s[0]).sum()
    print('base residual mirror %.1e ; nullity classes %d, classes+mirror %d' % (np.abs(r2).max(), nul(A1), nul(np.vstack([A1, A2]))), flush=True)
    V = [set(I[c]) | set(J[c]) for c in cl]
    pairs = sorted([(abs(np.log(rho[cl[a][0]]/rho[cl[b][0]])), a, b) for a in range(len(cl)) for b in range(a+1, len(cl)) if not V[a] & V[b]])
    ok = 0; tried = 0
    for g, a, b in pairs[:int(sys.argv[2])]:
        newc = [c for i, c in enumerate(cl) if i not in (a, b)] + [cl[a]+cl[b]]
        Z, nr = solve(Y, newc, prs, I, J); tried += 1
        if nr < 1e-11:
            gm = min(gp_margin(Z)); L = value(Z, 1e-9, ret=True); mc = T10.mcf(np.c_[Xof(Z).real, Xof(Z).imag])[0]
            print('merge', a, b, len(cl[a]), len(cl[b]), 'CONVERGED gp %.1e mcf %d L %d D %d' % (gm, mc, L[0], L[2]), flush=True)
            if gm > 1e-8 and mc <= 12: ok += 1; np.save('poor_merge_%d_%d.npy' % (a, b), Z)
        else: print('merge', a, b, len(cl[a]), len(cl[b]), 'no solution with mirrors kept (res %.1e)' % nr, flush=True)
    print('poor-valid merges', ok, 'of', tried)
