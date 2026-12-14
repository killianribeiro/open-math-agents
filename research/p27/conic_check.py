
import json, itertools, sys
from fractions import Fraction as F
import numpy as np
S=[(F(a),F(b)) for a,b in json.load(open(sys.argv[1]))]
n=len(S)
P=np.array([[float(a),float(b)] for a,b in S]); P=(P-P.mean(0)); P/=np.abs(P).max()
print("max denominator", max(max(a.denominator,b.denominator) for a,b in S))
def row(p): x,y=p; return np.array([x*x-y*y,2*x*y,x,y,1.0])
Rw=np.array([row(p) for p in P])
best=0; bestinfo=None; seen=set(); hist={}
def consider(v, src):
    global best,bestinfo
    v=v/np.linalg.norm(v)
    vals=np.abs(Rw@v)
    on=tuple(np.nonzero(vals<1e-9)[0])
    if on in seen: return
    seen.add(on); k=len(on); hist[k]=hist.get(k,0)+1
    if k>best: best=k; bestinfo=(on,src)
for Q in itertools.combinations(range(n),4):
    M=Rw[list(Q)]
    u,s,vt=np.linalg.svd(M)
    if s[3]/s[0]>1e-9: consider(vt[4],Q)
    else:
        for e in range(n):
            if e in Q: continue
            M2=Rw[list(Q)+[e]]; u,s2,vt2=np.linalg.svd(M2)
            consider(vt2[4],Q+(e,))
print("max points of X on one rectangular conic:",best, bestinfo); print("hist (#distinct conics by #points>=5):",{k:v for k,v in sorted(hist.items()) if k>=5})

