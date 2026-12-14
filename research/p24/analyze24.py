# P24: structure of P17's D-heavy sets (best vertex): class sizes, #equations vs rank (free equalities), nullity
import numpy as np, sys, json, collections
sys.path.insert(0,'../p17')
from lib import rho_pairs, classes, value, jac_rho
def loadX(f):
    d=json.load(open(f)); return np.array([float(a)+1j*float(b) for a,b in d['X']])
for f in sys.argv[1:]:
    X=loadX(f); best=None
    for a in range(len(X)):
        Y=1/np.conj(np.delete(X,a)-X[a]); L=value(Y,1e-9)
        if best is None or L>best[0]: best=(L,a,Y)
    L,a,Y=best
    I,J,rho=rho_pairs(Y); cl=[c for c in classes(rho,1e-9) if len(c)>=2]
    Jm=jac_rho(Y,I,J)
    R=np.array([(Jm[e]-Jm[c[0]])/rho[c[0]] for c in cl for e in c[1:]])
    s=np.linalg.svd(R,compute_uv=False); rk=(s>1e-8*s[0]).sum()
    hist=collections.Counter(len(c) for c in cl)
    print(f.split('/')[-1],'vertex',a,'L',value(Y,1e-9,ret=True)[:3],'eqs',len(R),'rank',rk,'free',len(R)-rk,'nullity',72-rk,'class sizes',dict(sorted(hist.items())),flush=True)
    np.save(f.split('/')[-1].replace('.json','_Y.npy'),Y)
