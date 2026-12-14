# Prover 30: exact-centre (tangent-normal) parametrisation of path/cycle classes, inverted frame (a = O).
# Class c (radius rho_c fixed): edge e has tangent line {z : Re(z e^{-i t_e}) = rho_c}  (normal angle t_e;
# in the original frame this is the circumcentre o_e = e^{i t_e}/(2 rho_c) of the triangle a,x,y).
# Interior path vertex between edges e,f:  P = rho e^{i(t_e+t_f)/2} / cos((t_e-t_f)/2)   (= o_e + o_f after inversion).
# Path end vertex on edge e:  P = (rho + i s) e^{i t_e}  (one extra free parameter s).
# Unknowns: the 36 points Y and all (t, s). Equations: every class slot P_c(v) = Y_v.  rho fixed.
# The collinear degeneracy (two consecutive edges on the same line) needs t_e = t_f, which forces P onto the circle,
# so it is no longer a cheap attractor (it was for the point-only formulation in lib30.py).
import numpy as np
from lib30 import gp, gpmeas, orig

class Model:
    def __init__(self, n, paths, rhos):
        """paths: list of (vertex list, is_cycle) ; rhos: per class"""
        self.n = n; self.paths = paths; self.rhos = np.array(rhos, float)
        self.toff = []; self.soff = []; o = 2*n
        for seq, cyc in paths:
            k = len(seq) if cyc else len(seq)-1
            self.toff.append((o, k)); o += k
        for seq, cyc in paths:
            if cyc: self.soff.append(None)
            else: self.soff.append(o); o += 2
        self.nv = o
        slots = []   # (class, vertex, kind, e, f/sidx)
        for c, (seq, cyc) in enumerate(paths):
            t0, k = self.toff[c]
            L = len(seq)
            for i, v in enumerate(seq):
                if cyc: slots.append((c, v, 0, t0+(i-1) % k, t0+i))
                elif i == 0: slots.append((c, v, 1, t0+0, self.soff[c]))
                elif i == L-1: slots.append((c, v, 1, t0+k-1, self.soff[c]+1))
                else: slots.append((c, v, 0, t0+i-1, t0+i))
        self.slots = slots
        S = np.array([(c, v, kd, e, f) for c, v, kd, e, f in slots])
        self.sc, self.sv, self.sk, self.se, self.sf = S.T
    def init_from_points(self, Y):
        z = np.zeros(self.nv); z[:self.n] = Y.real; z[self.n:2*self.n] = Y.imag
        for c, (seq, cyc) in enumerate(self.paths):
            t0, k = self.toff[c]; rho = self.rhos[c]
            for e in range(k):
                p = Y[seq[e]]; q = Y[seq[(e+1) % len(seq)]]
                d = q - p; foot = p - ((p*d.conjugate()).real/abs(d)**2)*d
                z[t0+e] = np.angle(foot)
            if not cyc:
                for j, (v, e) in enumerate([(seq[0], 0), (seq[-1], k-1)]):
                    th = z[t0+e]; z[self.soff[c]+j] = ((Y[v]-rho*np.exp(1j*th))/(1j*np.exp(1j*th))).real
        return z
    def resjac(self, z):
        n = self.n; Y = z[:n] + 1j*z[n:2*n]
        rho = self.rhos[self.sc]; te = z[self.se]; m = len(self.slots)
        P = np.zeros(m, complex); dE = np.zeros(m, complex); dF = np.zeros(m, complex)
        A = self.sk == 0
        tf = z[self.sf[A]]; h = (te[A]-tf)/2
        P[A] = rho[A]*np.exp(1j*(te[A]+tf)/2)/np.cos(h)
        dE[A] = P[A]*(0.5j + 0.5*np.tan(h)); dF[A] = P[A]*(0.5j - 0.5*np.tan(h))
        B = ~A; s = z[self.sf[B]]; ee = np.exp(1j*te[B])
        P[B] = (rho[B] + 1j*s)*ee; dE[B] = 1j*P[B]; dF[B] = 1j*ee
        R = P - Y[self.sv]
        F = np.r_[R.real, R.imag]
        J = np.zeros((2*m, self.nv)); a = np.arange(m)
        J[a, self.sv] = -1; J[m+a, n+self.sv] = -1
        np.add.at(J, (a, self.se), dE.real); np.add.at(J, (m+a, self.se), dE.imag)
        np.add.at(J, (a, self.sf), dF.real); np.add.at(J, (m+a, self.sf), dF.imag)
        return F, J
    def points(self, z):
        return z[:self.n] + 1j*z[self.n:2*self.n]

def newton(M, z, iters=40, tol=1e-13):
    F, J = M.resjac(z); f = np.linalg.norm(F)
    for it in range(iters):
        if np.abs(F).max() < tol: break
        dz = np.linalg.lstsq(J, -F, rcond=None)[0]; t = 1.0
        while t > 1e-4:
            z2 = z + t*dz; F2, J2 = M.resjac(z2); f2 = np.linalg.norm(F2)
            if np.isfinite(f2) and f2 < f: break
            t *= 0.5
        else: break
        z, F, J, f = z2, F2, J2, f2
    return z, np.abs(F).max()

def homotopy(M, z, h=0.05, corr=8, minstep=1e-5, maxjump=0.3):
    F0, _ = M.resjac(z); t = 0.0
    while t < 1.0:
        tn = min(1.0, t+h); zt = z.copy(); ok = False
        for k in range(corr):
            F, J = M.resjac(zt); G = F - (1-tn)*F0
            if not np.all(np.isfinite(G)): break
            if np.abs(G).max() < (1e-12 if tn == 1.0 else 1e-9): ok = True; break
            zt = zt + np.linalg.lstsq(J, -G, rcond=None)[0]
        if ok and np.abs(zt-z).max() < maxjump:
            z, t = zt, tn; h = min(h*1.5, 0.2); continue
        h *= 0.5
        if h < minstep: break
    return z, t
