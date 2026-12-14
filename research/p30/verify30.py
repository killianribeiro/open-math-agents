# 40-digit validation, independent of the solver parametrisation.
# 1) classify the 630 pairs by line distance in float (tol 1e-9); 2) refine all class equalities rho_e = rho_first(class)
#    by min-norm Newton in mpmath (dps 50); 3) recompute circumradii of (a,x,y) in the ORIGINAL frame at mp and re-group
#    (tol 1e-30); report gap to the nearest distinct radius; 4) GP over all triples / quadruples of the 37 points at mp.
import numpy as np, sys, itertools, importlib.util
import mpmath as mp
mp.mp.dps = 50
spec = importlib.util.spec_from_file_location('l17','/workspace/w20-erdos827/research/p17/lib.py'); l17 = importlib.util.module_from_spec(spec); spec.loader.exec_module(l17)

def refine(Y, tol=1e-9, prs=None):
    I, J, rho = l17.rho_pairs(Y)
    cl = [c for c in l17.classes(rho, tol) if len(c) >= 2]
    n = len(Y)
    X = [mp.mpf(float(v)) for v in Y.real] + [mp.mpf(float(v)) for v in Y.imag]
    eqs = [(c[0], e) for c in cl for e in c[1:]]
    def dist(X, i, j):
        px, py, qx, qy = X[i], X[n+i], X[j], X[n+j]
        return abs(px*qy - py*qx)/mp.sqrt((px-qx)**2 + (py-qy)**2)
    for it in range(12):
        Fl = [dist(X, I[a], J[a]) - dist(X, I[b], J[b]) for a, b in eqs]
        if prs:
            def Xp(k):
                if k == 0: return mp.mpc(0)
                y = mp.mpc(X[k-1], X[n+k-1]); return 1/mp.conj(y)
            s0 = Xp(prs[0][0]) + Xp(prs[0][1])
            for p, q in prs[1:]:
                d = Xp(p)+Xp(q)-s0; Fl += [d.real, d.imag]
        F = mp.matrix(Fl)
        nr = max(abs(f) for f in F)
        print('  mp newton it', it, 'max res', mp.nstr(nr, 5), flush=True)
        if nr < mp.mpf(10)**-45: break
        Yf = np.array([float(X[k]) for k in range(n)]) + 1j*np.array([float(X[n+k]) for k in range(n)])
        Jm = l17.jac_rho(Yf, I, J)          # float Jacobian is enough for quadratic->linear convergence at mp
        R = np.array([Jm[a]-Jm[b] for a, b in eqs])
        if prs:
            import mirror30
            _, A2 = mirror30.mres(Yf, prs); R = np.vstack([R, A2])
        # min-norm step in mp using float pseudo-inverse (iterative refinement)
        Rp = np.linalg.pinv(R, rcond=1e-10)
        dz = -Rp @ np.array([float(f) for f in F])
        # do the step with mp residual accuracy: dz from float is accurate to ~1e-16 relative per iteration
        for k in range(n):   # jac_rho columns are interleaved (x0,y0,x1,y1,...)
            X[k] += mp.mpf(float(dz[2*k])); X[n+k] += mp.mpf(float(dz[2*k+1]))
    return X, cl, I, J

def analyse(X, n):
    pts = [mp.mpc(0, 0)]
    for k in range(n):
        y = mp.mpc(X[k], X[n+k]); pts.append(1/mp.conj(y))
    m = len(pts)
    R = {}
    for i in range(1, m):
        for j in range(i+1, m):
            x, y = pts[i], pts[j]
            cr = abs((mp.conj(x)*y).imag)
            R[(i, j)] = abs(x)*abs(y)*abs(x-y)/(2*cr)
    items = sorted(R.items(), key=lambda t: t[1])
    groups = [[items[0]]]; gaps = []
    for it in items[1:]:
        if abs(it[1]-groups[-1][-1][1]) <= mp.mpf(10)**-30*it[1]: groups[-1].append(it)
        else: gaps.append(abs(it[1]-groups[-1][-1][1])/it[1]); groups.append([it])
    EX = 0; D = 0; sizes = []
    spread = mp.mpf(0)
    for g in groups:
        k = len(g); deg = {}
        for (i, j), _ in g: deg[i] = deg.get(i, 0)+1; deg[j] = deg.get(j, 0)+1
        assert max(deg.values()) <= 2
        D += sum(1 for v in deg.values() if v == 2); EX += k*max(0, k-12)
        if k >= 2: sizes.append(k); spread = max(spread, (g[-1][1]-g[0][1])/g[0][1])
    sizes.sort(reverse=True)
    # GP
    P = [(p.real, p.imag) for p in pts]
    mins = mp.inf
    for a, b, c in itertools.combinations(range(m), 3):
        ux, uy = P[b][0]-P[a][0], P[b][1]-P[a][1]; vx, vy = P[c][0]-P[a][0], P[c][1]-P[a][1]
        wx, wy = P[c][0]-P[b][0], P[c][1]-P[b][1]
        cr = abs(ux*vy-uy*vx); na, nb, nc = mp.sqrt(ux**2+uy**2), mp.sqrt(vx**2+vy**2), mp.sqrt(wx**2+wy**2)
        s = cr/max(na*nb, na*nc, nb*nc); mins = min(mins, s)
    minq = mp.inf
    for Q in itertools.combinations(range(m), 4):
        rows = [[P[i][0], P[i][1], P[i][0]**2+P[i][1]**2, 1] for i in Q]
        d = abs(mp.det(mp.matrix(rows)))
        ds = mp.mpf(1)
        for x, y in itertools.combinations(Q, 2): ds *= mp.sqrt((P[x][0]-P[y][0])**2+(P[x][1]-P[y][1])**2)
        minq = min(minq, d/ds**(mp.mpf(2)/3))
    return dict(L=EX+21*D, EX=EX, D=D, sizes=sizes, spread=spread, mingap=min(gaps), mins=mins, minq=minq), pts

if __name__ == '__main__':
    f = sys.argv[1]; Y = np.load(f); n = len(Y)
    prs = None
    if len(sys.argv) > 2 and sys.argv[2] == 'mirror':
        sys.path.insert(0, '/workspace/w20-erdos827/research/p30'); import mirror30; prs = mirror30.mirror_pairs(Y); print('imposing', len(prs), 'mirror pairs')
    X, cl, I, J = refine(Y, prs=prs)
    res, pts = analyse(X, n)
    mp.mp.dps = 40
    print(f, 'L', res['L'], 'EX', res['EX'], 'D', res['D'], 'class sizes(>=2)', res['sizes'][:8], '...',
          'max class spread', mp.nstr(res['spread'], 3), 'min rel gap between distinct radii', mp.nstr(res['mingap'], 3),
          'GP min|sin|', mp.nstr(res['mins'], 4), 'min concyc', mp.nstr(res['minq'], 4), flush=True)
    if prs:
        # mp check of the conic: fit the rectangular conic through 5 of the 24 points at mp, count points on it and exact pairs
        pts_ = pts; S = sorted(set(k for pq in prs for k in pq))
        rows = [[p.real**2-p.imag**2, 2*p.real*p.imag, p.real, p.imag, 1] for p in [pts_[k] for k in S[:4]]]
        M = mp.matrix(rows); # null vector of 4x5 -> solve with last coord = 1
        A = mp.matrix([[r[1], r[2], r[3], r[4]] for r in rows]); b = mp.matrix([-r[0] for r in rows]); c = mp.lu_solve(A, b)
        coef = [1, c[0], c[1], c[2], c[3]]
        val = lambda p: coef[0]*(p.real**2-p.imag**2)+coef[1]*2*p.real*p.imag+coef[2]*p.real+coef[3]*p.imag+coef[4]
        on = [k for k in range(len(pts_)) if abs(val(pts_[k])) < mp.mpf(10)**-30]
        off = min(abs(val(pts_[k])) for k in range(len(pts_)) if k not in on)
        cen = (pts_[prs[0][0]]+pts_[prs[0][1]])/2
        npair = sum(1 for p, q in prs if abs(pts_[p]+pts_[q]-2*cen) < mp.mpf(10)**-30)
        print('mp conic: points on it', len(on), 'exact pairs', npair, '-> centre-free count', len(on)-npair, 'nearest off-conic residual', mp.nstr(off, 3))
    out = f.replace('.npy', '_mp40.txt')
    with open(out, 'w') as fh:
        fh.write('# a=0 (original frame); 37 points x_k = 1/conj(Y_k), 40 digits (row 0 = a)\n')
        for p in pts: fh.write(mp.nstr(p.real, 40) + ' ' + mp.nstr(p.imag, 40) + '\n')
