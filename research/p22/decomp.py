
import numpy as np, itertools, sys, glob
def analyze(P, tol=1e-7):
    n=len(P); z=P[:,0]+1j*P[:,1]
    # mirror test for (Z={x,y}, {b,c}): Im[(b-x)(b-y)conj((c-x)(c-y))]=0 (scaled)
    cnt=0; para=0; orth=0; Qcount={}
    for x,y in itertools.combinations(range(n),2):
        m=(z[x]+z[y])/2; w=(z-m)**2; wx=w[x]
        others=[i for i in range(n) if i not in (x,y)]
        for b,c in itertools.combinations(others,2):
            u=w[b]-wx; v=w[c]-wx
            val=(u*np.conj(v)).imag/(abs(u)*abs(v)+1e-300)
            if abs(val)<tol:
                Q=tuple(sorted((x,y,b,c))); Qcount[Q]=Qcount.get(Q,0)+1; cnt+=1
    hist={}
    for Q,k in Qcount.items(): hist[k]=hist.get(k,0)+1
    return cnt,hist
for f in sys.argv[1:]:
    P=np.load(f)
    if P.ndim==1 and np.iscomplexobj(P): P=np.stack([P.real,P.imag],1)
    if P.ndim==2 and P.shape[1]==2 and len(P)==37:
        c,h=analyze(P); print(f,"M=",c,"Q-hist",dict(sorted(h.items())))
    else: print(f,P.shape)
