# float checker: gp (collinear / concyclic), #orth, and the leaf's conic cap
# (max symmetric-free subset of X on one rectangular conic).
import sys, json, itertools
import numpy as np
from fractions import Fraction as Fr
P = np.array([[float(Fr(c)) for c in p] for p in json.load(open(sys.argv[1]))])
n = len(P); s = np.abs(P).max(); P = P / s
x, y = P[:,0], P[:,1]
quads = np.array(list(itertools.combinations(range(n),4)))
# rect conic rows [x^2-y^2, 2xy, x, y, 1]
R = np.stack([x*x-y*y, 2*x*y, x, y, np.ones(n)], axis=1)
M = R[quads]                       # (q,4,5)
_,sv,Vt = np.linalg.svd(M)
coef = Vt[:,-1,:]                  # (q,5)
sec = sv[:,-1]                     # 4x5 has 4 sv; small 4th => pencil (orth or collinear-ish)
vals = coef @ R.T                  # (q,n)
scale = np.abs(R).max(axis=1)
on = np.abs(vals) < 1e-9
best = 0; worst=None
A,B,D,E,F = coef.T
den = A*A+B*B
cx = -(A*D+B*E)/(2*den); cy = (A*E-B*D)/(2*den)
for i in np.argsort(-on.sum(1))[:2000]:
    idx = np.where(on[i])[0]
    if len(idx) <= 12: break
    if den[i] < 1e-12: continue
    pts = P[idx]; c = np.array([cx[i],cy[i]])
    refl = 2*c - pts
    used=set(); cls=0
    for a in range(len(idx)):
        if a in used: continue
        cls+=1
        for b in range(a+1,len(idx)):
            if np.abs(refl[a]-pts[b]).max()<1e-9: used.add(b)
    if cls>best: best=cls; worst=(len(idx),cls)
print('max points on a conic', on.sum(1).max(), 'max symmetric-free classes >12 found:', worst)
# gp
col=0
for i,j,k in itertools.combinations(range(n),3):
    if abs((P[j,0]-P[i,0])*(P[k,1]-P[i,1])-(P[j,1]-P[i,1])*(P[k,0]-P[i,0]))<1e-12: col+=1
C = np.stack([x*x+y*y, x, y, np.ones(n)],axis=1)
cyc = (np.abs(np.linalg.det(C[quads]))<1e-12).sum()
def perp(a,b,c,d): return (a-b)@(c-d)
orth=0
for q in quads:
    a,b,c,d = P[q]
    if abs(perp(a,b,c,d))<1e-10 and abs(perp(a,c,b,d))<1e-10: orth+=1
print('collinear',col,'concyclic',cyc,'orth',orth)
