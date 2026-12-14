# Prover 30: exact-class Gauss-Newton (min-norm Newton projection) in the inverted frame.
# a = O. Original point x_k = 1/conj(Y_k). Triple {a,x,y} has circumradius r  <=>  line Y_x Y_y at distance 1/(2r) from O.
# A class = set of lines tangent to the circle |z| = rho; each point has 2 tangents => degree <= 2 (path/cycle union).
# Equation per edge (i,j) of class c:  dist(line YiYj, O)^2 - rho_c^2 = 0.
import numpy as np, itertools

def gpmeas(P):
    # copied from ../p25/lib.py. P includes O as row 0. returns (|sin| per triple, normalised concyclic det per quad)
    m=len(P)
    T=np.array(list(itertools.combinations(range(m),3)))
    a=P[T[:,1]]-P[T[:,0]]; b=P[T[:,2]]-P[T[:,0]]; c=P[T[:,2]]-P[T[:,1]]
    cr=np.abs(a[:,0]*b[:,1]-a[:,1]*b[:,0])
    na=np.linalg.norm(a,axis=1); nb=np.linalg.norm(b,axis=1); nc=np.linalg.norm(c,axis=1)
    s=cr/np.maximum.reduce([na*nb,na*nc,nb*nc])
    Q=np.array(list(itertools.combinations(range(m),4)))
    L=np.c_[P,(P**2).sum(1),np.ones(m)]
    d=np.abs(np.linalg.det(L[Q]))
    pts=P[Q]; ds=np.ones(len(Q))
    for x,y in itertools.combinations(range(4),2): ds=ds*np.linalg.norm(pts[:,x]-pts[:,y],axis=1)
    q=d/ds**(2/3)
    return s,q

def unpack(z, n, m):
    return z[:n] + 1j*z[n:2*n], z[2*n:2*n+m]

def resjac(z, n, edges, cls, m):
    Y, rho = unpack(z, n, m)
    I, Jj = edges[:,0], edges[:,1]
    p, q = Y[I], Y[Jj]
    c = (p.conjugate()*q).imag
    d = p - q; d2 = (d*d.conjugate()).real
    r = rho[cls]
    F = c*c/d2 - r*r
    E = len(F); J = np.zeros((E, 2*n+m)); a = np.arange(E)
    A = 2*c/d2; B = c*c/d2**2
    np.add.at(J, (a, I),       A*q.imag - B*2*d.real)
    np.add.at(J, (a, n+I),    -A*q.real - B*2*d.imag)
    np.add.at(J, (a, Jj),     -A*p.imag + B*2*d.real)
    np.add.at(J, (a, n+Jj),    A*p.real + B*2*d.imag)
    np.add.at(J, (a, 2*n+cls), -2*r)
    return F, J

def newton(z, n, edges, cls, m, iters=300, tol=1e-13, fixrho=True, maxstep=None):
    F, J = resjac(z, n, edges, cls, m); f = np.linalg.norm(F)
    for it in range(iters):
        if np.abs(F).max() < tol: return z, np.abs(F).max(), it
        if fixrho: J[:, 2*n:] = 0
        dz = np.linalg.lstsq(J, -F, rcond=None)[0]
        t = 1.0
        while t > 1e-4:
            z2 = z + t*dz; F2, J2 = resjac(z2, n, edges, cls, m); f2 = np.linalg.norm(F2)
            if np.isfinite(f2) and f2 < f: break
            t *= 0.5
        else:
            return z, np.abs(F).max(), it
        z, F, J, f = z2, F2, J2, f2
    return z, np.abs(F).max(), iters

def orig(Y):
    return np.r_[[0], 1/np.conj(Y)]

def gp(Y):
    X = orig(Y); s, q = gpmeas(np.c_[X.real, X.imag]); return s.min(), q.min()

def gp_inv(Y):
    # inverted-frame cross-check (equivalent conditions under inversion about a)
    s, q = gpmeas(np.c_[np.r_[0, Y.real], np.r_[0, Y.imag]]); return s.min(), q.min()

def lm(z, n, edges, cls, m, iters=2000, tol=1e-13, fixrho=True, lam=1e-3):
    """min-norm Levenberg-Marquardt: dz = -J^T (J J^T + lam I)^-1 F"""
    F, J = resjac(z, n, edges, cls, m); f = np.linalg.norm(F)
    for it in range(iters):
        if np.abs(F).max() < tol: return z, np.abs(F).max(), it
        if fixrho: J[:, 2*n:] = 0
        A = J @ J.T; A[np.diag_indices_from(A)] += lam*(1+np.diag(A))
        try: dz = -J.T @ np.linalg.solve(A, F)
        except np.linalg.LinAlgError: lam *= 10; continue
        z2 = z + dz; F2, J2 = resjac(z2, n, edges, cls, m); f2 = np.linalg.norm(F2)
        if np.isfinite(f2) and f2 < f:
            z, F, J, f = z2, F2, J2, f2; lam = max(lam/3, 1e-12)
        else:
            lam *= 4
            if lam > 1e8: break
    return z, np.abs(F).max(), it

def homotopy(z, n, edges, cls, m, steps=40, corr=8, tol=1e-12, fixrho=True, minstep=1e-4, verbose=False):
    """track F(z) = (1-t) F(z0) from t=0 to 1 with min-norm Newton corrector; adaptive step"""
    F0, _ = resjac(z, n, edges, cls, m); t = 0.0; h = 1.0/steps
    while t < 1.0:
        tn = min(1.0, t+h); zt = z.copy(); ok = False
        for k in range(corr):
            F, J = resjac(zt, n, edges, cls, m)
            G = F - (1-tn)*F0
            if not np.all(np.isfinite(G)): break
            if np.abs(G).max() < max(tol, 1e-9*(tn<1)): ok = True; break
            if fixrho: J[:, 2*n:] = 0
            zt = zt + np.linalg.lstsq(J, -G, rcond=None)[0]
        if ok:
            # crude sanity: no huge jump
            if np.abs(zt-z).max() < 0.5:
                z, t = zt, tn; h = min(h*1.5, 0.2); continue
        h *= 0.5
        if h < minstep: return z, t
    return z, t
