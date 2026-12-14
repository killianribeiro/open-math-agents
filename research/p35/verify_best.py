
import numpy as np, itertools, sys
sys.path.insert(0,'/workspace/p35-erdos827/research/p35'); sys.path.insert(0,'/workspace/p35-erdos827/research/p10'); sys.path.insert(0,'/workspace/p35-erdos827/research/p6')
import t as T10
from fullcheck import float_decomp
P=np.load(sys.argv[1]); R=np.c_[P.real,P.imag]
for tol in (1e-7,1e-9,1e-11):
    Qc,NZ=float_decomp(R,tol); h={}
    for k in Qc.values(): h[k]=h.get(k,0)+1
    print("tol",tol,"RectPairs",sum(Qc.values()),h,"maxNZ",max(NZ.values()))
for tol in (1e-7,1e-9,1e-11): print("bruteM tol",tol,T10.bruteM(R,tol))
print("fastM",T10.fastM(P))
print("gp",T10.gpvals(P)[:2]); mc,con=T10.mcf(R); print("mcf",mc,con[:4])
# additive coincidences: sums
S=sorted(((P[a]+P[b]),a,b) for a,b in itertools.combinations(range(37),2))
from collections import Counter
c=Counter((round(s.real,8),round(s.imag,8)) for s,a,b in S)
print("midpoint multiplicities",sorted([v for v in c.values() if v>1],reverse=True))
