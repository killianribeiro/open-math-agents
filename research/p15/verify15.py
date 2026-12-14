
import sys; sys.path.insert(0,'.'); sys.path.insert(0,'/workspace/p5/scratch')
import numpy as np, itertools, mpmath as mp
from p5_eval import radii, TRI, classes
mp.mp.dps=40
def R2(p,q,r):
    a=mp.sqrt((q[0]-r[0])**2+(q[1]-r[1])**2); b=mp.sqrt((p[0]-r[0])**2+(p[1]-r[1])**2); c=mp.sqrt((p[0]-q[0])**2+(p[1]-q[1])**2)
    ar=abs((q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]))/2
    return a*b*c/(4*ar)
def verify(f):
    P=np.load(f); P=P-P.mean(0); P/=np.abs(P).max()
    R=radii(P); n=37
    # relative gap between equal-class radii and nearest unequal
    print(f)
    for a in range(n):
        idx=[i for i,t in enumerate(TRI) if a in t]
        for cl in classes(R,idx,1e-9):
            if len(cl)>=13:
                vals=[R2(*[[mp.mpf(float(z)) for z in P[k]] for k in TRI[i]]) for i in cl]
                spread=max(abs(v/vals[0]-1) for v in vals)
                others=[R[i] for i in idx if i not in cl]
                near=min(abs(o/float(vals[0])-1) for o in others)
                links=[tuple(x for x in TRI[i] if x!=a) for i in cl]
                deg={}
                for u,v in links: deg[u]=deg.get(u,0)+1; deg[v]=deg.get(v,0)+1
                print('  a=%d class %d: mp spread %.1e nearest other %.1e link vertices %d max link degree %d'%(a,len(cl),spread,near,len(deg),max(deg.values())))
    col=1; cyc=1
    for t in itertools.combinations(range(n),3):
        p,q,r=[ [mp.mpf(float(z)) for z in P[k]] for k in t]
        cr=abs((q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]))/2
        d=max(mp.sqrt((x[0]-y[0])**2+(x[1]-y[1])**2) for x,y in itertools.combinations([p,q,r],2))
        col=min(col,cr/d**2)
    for Q in itertools.combinations(range(n),4):
        rs=sorted(R2(*[[mp.mpf(float(z)) for z in P[k]] for k in t]) for t in itertools.combinations(Q,3))
        cyc=min(cyc,min(rs[i+1]/rs[i]-1 for i in range(3)))
    print('  mp40 min norm collinear %.2e ; min relative radius gap in 4-sets %.2e'%(col,cyc))
for f in sys.argv[1:]: verify(f)
