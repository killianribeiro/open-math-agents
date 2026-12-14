
# P36: local rigidity of the radius-class structure at a. Jacobian of all equal-circumradius equations
# (for every class at a with k triples: k-1 equations R(T_i)-R(T_1)=0) w.r.t. all 74 coordinates.
# dim of solution germ (if the variety is smooth there) ~ 74 - rank; similarity gauge = 4.
import numpy as np, sys, glob, os
sys.path.insert(0,'/workspace/p36-erdos827/research/p34')
from an34 import load, classes
def R(a,x,y):
    cr=abs(((x-a).conjugate()*(y-a)).imag); return abs(x-a)*abs(y-a)*abs(x-y)/(2*cr)
def gradR(P,i0,i,j,h=1e-7):
    g=np.zeros(2*len(P))
    for idx in (i0,i,j):
        for c,d in ((0,1),(1,1j)):
            Pp=P.copy(); Pp[idx]+=h*d; Pm=P.copy(); Pm[idx]-=h*d
            g[2*idx+c]=(R(Pp[i0],Pp[i],Pp[j])-R(Pm[i0],Pm[i],Pm[j]))/(2*h)
    return g
for f in sys.argv[1:]:
    X=load(f); G=classes(X); rows=[]
    for g in G:
        if len(g)<2: continue
        _,i1,j1=g[0]; g1=gradR(X,0,i1,j1)/g[0][0]
        for r,i,j in g[1:]: rows.append(gradR(X,0,i,j)/r-g1)
    J=np.array(rows); s=np.linalg.svd(J,compute_uv=False)
    neq=len(rows)
    gaps=[(s[i]/s[i+1],i+1) for i in range(len(s)-1)]
    big=sorted(gaps,reverse=True)[:3]
    print(os.path.basename(f),'neq',neq,'top sv',s[0],'smallest sv',s[-8:].round(10).tolist(),'largest gaps (ratio,rank)',[(float(round(a,1)),b) for a,b in big])
