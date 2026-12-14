# constructive (exact-tangent) start + min-norm Newton for prescribed path classes
import numpy as np, sys
sys.path.insert(0, '/workspace/w20-erdos827/research/p30')
from lib30 import *

def tangents(P, rho):
    ph = np.angle(P); al = np.arccos(min(1.0, rho/abs(P)))
    return [ph+al, ph-al]
def meet(t1, t2, rho):
    return rho*np.exp(1j*(t1+t2)/2)/np.cos((t1-t2)/2)
def angdist(a,b):
    return abs((a-b+np.pi)%(2*np.pi)-np.pi)

def build_path(Y, have, seq, rho, rng):
    """Y: complex array (len 36, NaN = not yet placed); seq: list of vertex ids; mutates Y. returns edges"""
    k = len(seq)-1; theta_in = None
    for i in range(k):
        u = seq[i]; v = seq[i+1]
        tu = tangents(Y[u], rho)
        if theta_in is None: tout = tu[rng.integers(2)]
        else: tout = max(tu, key=lambda t: angdist(t, theta_in))
        if have[v]:
            tv = tangents(Y[v], rho); theta_in = min(tv, key=lambda t: angdist(t, tout))
        else:
            # new point: if next-next exists use its tangent, else free along line
            if i+2 <= k and have[seq[i+2]]:
                tw = tangents(Y[seq[i+2]], rho)
                cands = [t for t in tw if angdist(t, tout) > 0.15]
                tw2 = cands[rng.integers(len(cands))] if cands else tw[0]
                Y[v] = meet(tout, tw2, rho)
                # v's incoming normal tout; its outgoing will be the other tangent = tw2 line (consistent)
            else:
                T = rho*np.exp(1j*tout); dirv = 1j*np.exp(1j*tout)
                Y[v] = T + dirv*rng.uniform(0.3, 2.5)*rho*rng.choice([-1,1])
            have[v] = True; theta_in = tout
    return [(seq[i], seq[i+1]) for i in range(k)]

def random_instance(ks, rng, n=36, rhos=None, newfrac=None):
    for _ in range(1000):
        out = random_instance0(ks, rng, n, rhos, newfrac)
        e = out[2]; keys = set(tuple(sorted(x)) for x in e.tolist())
        if len(keys) == len(e): return out
    raise RuntimeError('no simple instance')

def random_instance0(ks, rng, n=36, rhos=None, newfrac=None):
    m = len(ks); Y = np.full(n, np.nan+0j); have = np.zeros(n, bool)
    rhos = rhos if rhos is not None else np.sort(rng.uniform(0.25, 0.6, m))[::-1]
    edges=[]; cls=[]
    order_new = list(rng.permutation(n)); 
    for c, k in enumerate(ks):
        nv = min(k+1, n); cyc = (k == n)
        if c == 0:
            seq = order_new[:nv]; order_new = order_new[nv:]
            Y[seq[0]] = rng.uniform(1.0, 2.0)*np.exp(1j*rng.uniform(0, 2*np.pi)); have[seq[0]] = True
        else:
            remaining_new = len(order_new); later = sum(min(kk+1,n) for kk in ks[c+1:])
            # how many new points this class gets
            nnew = remaining_new if c == m-1 else min(remaining_new, max(0, (remaining_new*nv)//(sum(min(kk+1,n) for kk in ks[c:])) ))
            exist = [i for i in np.flatnonzero(have) if abs(Y[i]) > rhos[c]*1.05]
            exist = list(rng.permutation(exist))[:nv-nnew]
            nnew = nv - len(exist)
            newp = order_new[:nnew]; order_new = order_new[nnew:]
            # interleave: spread new points as evenly as possible, start with an existing point
            pat = np.zeros(nv, bool); idx = np.linspace(1, nv-1, nnew).round().astype(int) if nnew else []
            for t in idx: pat[t] = True
            while pat.sum() < nnew: pat[rng.choice(np.flatnonzero(~pat))] = True
            if pat[0]: pat[0]=False; pat[rng.choice(np.flatnonzero(~pat))]=True
            ei = iter(exist); ni = iter(newp)
            seq = [next(ni) if p else next(ei) for p in pat]
        es = build_path(Y, have, list(seq), rhos[c], rng)
        edges += es; cls += [c]*len(es)
    # any point never used: random placement
    for i in range(n):
        if not have[i]: Y[i] = rng.uniform(1,3)*np.exp(1j*rng.uniform(0,2*np.pi)); have[i]=True
    return Y, np.array(rhos), np.array(edges), np.array(cls)

if __name__ == '__main__':
    import time
    sys.path.insert(0,'/workspace/w20-erdos827/research/p17')
    import importlib.util
    spec = importlib.util.spec_from_file_location('l17','/workspace/w20-erdos827/research/p17/lib.py'); l17 = importlib.util.module_from_spec(spec); spec.loader.exec_module(l17)
    ks = [int(x) for x in sys.argv[1].split(',')]; N = int(sys.argv[2]); seed = int(sys.argv[3])
    rng = np.random.default_rng(seed); n=36; good=0; tag='_'.join(map(str,ks))
    for s in range(N):
        Y, rhos, edges, cls = random_instance(ks, rng)
        m = len(ks); F0,_ = resjac(np.r_[Y.real,Y.imag,rhos], n, edges, cls, m)
        z,tt = homotopy(np.r_[Y.real,Y.imag,rhos], n, edges, cls, m); z,nr,it = newton(z, n, edges, cls, m, iters=30)
        Y2,_ = unpack(z,n,m)
        if nr < 1e-12:
            s1,q1 = gp(Y2); L,EX,D,det = l17.value(Y2, tol=1e-9, ret=True)
            big = sorted([k for k,d in det if k>=13], reverse=True)
            g = s1>1e-6 and q1>1e-7
            print(s, 'init_res %.1e'%np.abs(F0).max(), 'it',it, 'gp %.2e %.2e'%(s1,q1), 'L',L,'EX',EX,'D',D,'big',big, 'GOOD' if g else '', flush=True)
            if g:
                good+=1; np.save(f'/workspace/w20-erdos827/research/p30/c_{tag}_{seed}_{s}.npy', Y2)
        else: print(s,'noconv %.1e'%nr, 'init %.1e'%np.abs(F0).max(), 't',round(tt,4), flush=True)
    print('good',good,'of',N)
