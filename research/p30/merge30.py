# P30: targeted merging in P17/P24's D-heavy family: try to make THREE classes >= 19 edges while keeping D (~322).
# Start: P24's mb_cont_7 (classes 24,16,16; D 322). Candidate = merge a class into one of the target classes
# (vertex-disjoint, so max degree stays 2). Try ALL candidates (P24 tried <= 100 focused on the largest).
import numpy as np, sys, time
sys.path.insert(0, '/workspace/w20-erdos827/research/p17')
from lib import rho_pairs, classes, value, jac_rho
from build import polish, gp_margin, eqs_res_jac

def cont_merge(Y, oldc, x, y, I, J, steps=20, gpthr=1e-8):
    # continuation: drive log(rho_x/rho_y) from g0 to 0 while keeping all other class equalities (min-norm Newton)
    _, _, rho = rho_pairs(Y); ex, ey = oldc[x][0], oldc[y][0]
    g0 = np.log(rho[ex]/rho[ey]); others = [c for i, c in enumerate(oldc) if i not in (x, y)] + [oldc[x], oldc[y]]
    t = 0.0; h = 1.0/steps
    while t < 1.0:
        tn = min(1.0, t+h); Z = Y.copy(); ok = False
        for it in range(10):
            res, A = eqs_res_jac(Z, others, I, J, None)
            _, _, rz = rho_pairs(Z); Jm = jac_rho(Z, I, J)
            gres = np.log(rz[ex]/rz[ey]) - (1-tn)*g0
            grow = Jm[ex]/rz[ex] - Jm[ey]/rz[ey]
            R = np.r_[res, gres]; A2 = np.vstack([A, grow])
            if MIRROR:
                r3, A3 = MS.mres(Z, PRS); R = np.r_[R, r3]; A2 = np.vstack([A2, A3])
            if np.abs(R).max() < 1e-12: ok = True; break
            d = np.linalg.lstsq(A2, -R, rcond=1e-10)[0]
            Z = Z + d[0::2] + 1j*d[1::2]
            if not np.all(np.isfinite(Z)) or np.abs(Z).max() > 1e3 or np.abs(Z).min() < 1e-3: break
        if ok and np.abs(Z-Y).max() < 0.2 and min(gp_margin(Z)) > gpthr*0.1:
            Y, t = Z, tn; h = min(h*1.5, 0.25)
        else:
            h /= 2
            if h < 1e-3: return Y, 1.0
    return Y, 0.0

def verts(c, I, J): return set(int(I[e]) for e in c) | set(int(J[e]) for e in c)
def run(Yfile, seed, T, out, gpthr=1e-8, ntarget=3, goal=19):
    rng = np.random.default_rng(seed)
    Y = np.load(Yfile); I, J, rho = rho_pairs(Y)
    cl = [list(map(int, c)) for c in classes(rho, 1e-9) if len(c) >= 2]
    merged = [[i] for i in range(len(cl))]
    global PRS
    if MIRROR: PRS = MS.mirror_pairs(Y); print('mirror pairs kept:', len(PRS), flush=True)
    v0 = value(Y, 1e-9, ret=True)
    print('start L', v0[0], 'EX', v0[1], 'D', v0[2], 'sizes', sorted([len(c) for c in cl], reverse=True)[:8], 'gp', gp_margin(Y), flush=True)
    t0 = time.time(); fails = set(); best = None
    while time.time()-t0 < T:
        cur = [sum((cl[i] for i in g), []) for g in merged]
        _, _, rho = rho_pairs(Y); V = [verts(c, I, J) for c in cur]
        sizes = sorted([len(c) for c in cur], reverse=True)
        phi = lambda sz: sum(min(k, goal+1) for k in sorted(sz, reverse=True)[:ntarget])
        if phi(sizes) >= ntarget*goal and sum(1 for k in sizes if k >= goal) >= ntarget: print('GOAL reached', flush=True); break
        p0 = phi(sizes); cands = []
        for x in range(len(cur)):
            for y in range(x+1, len(cur)):
                if V[x] & V[y]: continue
                key = (tuple(sorted(merged[x])), tuple(sorted(merged[y])))
                if key in fails: continue
                sz2 = [len(cur[i]) for i in range(len(cur)) if i not in (x, y)] + [len(cur[x])+len(cur[y])]
                dphi = phi(sz2) - p0
                if dphi <= 0: continue
                gap = abs(np.log(rho[cur[x][0]]/rho[cur[y][0]]))
                cands.append((-dphi + GAPW*gap + 0.5*rng.random(), x, y, key))
        if not cands: print('no candidates left', flush=True); break
        cands.sort(); cands = cands[:MAXC]; ok = False; nres = 0; ngp = 0; bestgm = 0
        for sc, a, b, key in cands:
            if time.time()-t0 > T: break
            newm = [g for i, g in enumerate(merged) if i not in (a, b)] + [merged[a]+merged[b]]
            newc = [sum((cl[i] for i in g), []) for g in newm]
            Z, r = (MS.solve(Y, newc, PRS, I, J) if MIRROR else polish(Y, newc, I, J, iters=40))
            if r >= 1e-12 and USE_CONT:
                Z, r = cont_merge(Y, cur, a, b, I, J)
                if r < 1e-12: Z, r = (MS.solve(Z, newc, PRS, I, J, iters=10) if MIRROR else polish(Z, newc, I, J, iters=10))
            if r >= 1e-12: nres += 1
            if r < 1e-12:
                gm = gp_margin(Z); bestgm = max(bestgm, min(gm))
                if min(gm) <= gpthr: ngp += 1
                if min(gm) > gpthr and MIRROR:
                    mc = MS.T10.mcf(np.c_[MS.Xof(Z).real, MS.Xof(Z).imag])[0]
                    if mc > 12: ngp += 1; fails.add(key); continue
                if min(gm) > gpthr:
                    L = value(Z, 1e-9, ret=True)
                    Y = Z; merged = newm; ok = True
                    sz = sorted([k for k, d in L[3]], reverse=True)[:6]
                    print(('mcf %d ' % mc if MIRROR else '') + '%.0fs merge +%d -> L=%d EX=%d D=%d gp=(%.1e,%.1e) top %s' % (time.time()-t0, len(cl[0]) if False else len(sum((cl[i] for i in merged[-1]), [])), L[0], L[1], L[2], gm[0], gm[1], sz), flush=True)
                    np.save(out, Y); best = L
                    break
            fails.add(key)
        if not ok: print('stalled: %d candidates, %d no-converge, %d gp-fail (best min margin %.1e)' % (len(cands), nres, ngp, bestgm), flush=True); break
    print('final', best[:3] if best else None, flush=True)
USE_CONT = True; GAPW = 300.0; MAXC = 60; MIRROR = False; PRS = None
import mirror30 as MS
if __name__ == '__main__':
    import os; GAPW = float(os.environ.get('GAPW', 300)); USE_CONT = os.environ.get('CONT', '1') == '1'; MIRROR = os.environ.get('MIRROR', '0') == '1'; MAXC = int(os.environ.get('MAXC', 60))
    run(sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), sys.argv[4], float(os.environ.get('GPTHR', 1e-8)), int(os.environ.get('NT', 3)), int(os.environ.get('GOAL', 19)))
