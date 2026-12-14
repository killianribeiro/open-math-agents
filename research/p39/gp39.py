# 40-digit GP check of the smallest concyclic/collinear determinants
import numpy as np, sys, itertools, mpmath as mp
mp.mp.dps=45
f=sys.argv[1]
rows=[l.split() for l in open(f) if l.strip() and not l.startswith('#')]
P=[(mp.mpf(a),mp.mpf(b)) for a,b in rows]; n=len(P)
Xf=np.array([[float(a),float(b)] for a,b in P])
def cd(c):
    M=np.array([[Xf[i,0],Xf[i,1],Xf[i,0]**2+Xf[i,1]**2,1] for i in c]); return abs(np.linalg.det(M))
cands=sorted(itertools.combinations(range(n),4),key=cd)[:15]
def cdm(c):
    return abs(mp.det(mp.matrix([[P[i][0],P[i][1],P[i][0]**2+P[i][1]**2,1] for i in c])))
print(f.split('/')[-1],'smallest concyclic dets (45 digits):',[mp.nstr(cdm(c),5) for c in cands[:6]])
