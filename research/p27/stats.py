
import numpy as np, itertools, glob, sys
from collections import Counter
def stats(P, tol=1e-9):
    n=len(P); z=P[:,0]+1j*P[:,1]
    sc=np.abs(z).max()
    # sums
    sums=Counter(); 
    keyf=lambda w: (round(w.real/sc,8), round(w.imag/sc,8))
    for i,j in itertools.combinations(range(n),2): sums[keyf(z[i]+z[j])]+=1
    par=sum(m*(m-1)//2 for m in sums.values())
    ms=sorted(sums.values(),reverse=True)
    diffs=Counter()
    for i in range(n):
        for j in range(n):
            if i!=j: diffs[keyf(z[i]-z[j])]+=1
    quads=sum(r*(r-1) for r in diffs.values())
    # orth
    orth=0
    for Q in itertools.combinations(range(n),4):
        a,b,c,d=(z[k] for k in Q)
        s=lambda u,v:(u*np.conj(v)).real/(abs(u)*abs(v))
        if abs(s(a-b,c-d))<tol and abs(s(a-c,b-d))<tol: orth+=1
    return dict(par=par, quads=quads, quads_over8=quads/8, top_m=ms[:4], maxr=max(diffs.values()), orth=orth)
for f in sys.argv[1:]:
    P=np.load(f)
    if np.iscomplexobj(P): P=np.stack([P.real,P.imag],1)
    print(f.split('/')[-1], stats(P))

