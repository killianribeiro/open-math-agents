
import sys; sys.path.insert(0,'/workspace/p5/scratch')
import numpy as np, itertools
from p5_eval import radii, TRI, classes
def comps(edges):
    par={}
    def f(x):
        par.setdefault(x,x)
        while par[x]!=x: x=par[x]
        return x
    for u,v in edges: par[f(u)]=f(v)
    return len({f(x) for x in par})
def L(f,tol=1e-9):
    P=np.load(f); R=radii(P); best=(-1,None); tot=[]
    for a in range(37):
        idx=[i for i,t in enumerate(TRI) if a in t]
        EXa=0; d2=0; info=[]
        for cl in classes(R,idx,tol):
            k=len(cl); links=[tuple(x for x in TRI[i] if x!=a) for i in cl]
            C=comps(links)
            deg={}
            for u,v in links: deg[u]=deg.get(u,0)+1; deg[v]=deg.get(v,0)+1
            ends=sum(1 for x in deg if deg[x]==1)
            cyc = sum(1 for x in deg if deg[x]==2)==len(deg) and len(deg)>0
            Pth = 0 if cyc else C - (0)  # number of path components = C minus cycle components
            # count cycle components: components whose vertices all have degree 2
            EXa+=k*max(0,k-12); d2+=k-Pth
            if k>=3: info.append((k,Pth))
        La=EXa+21*d2; tot.append((a,EXa,d2,La,info))
    m=max(tot,key=lambda x:x[3])
    print(f.split('/')[-1],'max L(a)=%d at a=%d: EX_a=%d d2=%d classes(k,P)=%s | threshold 13481'%(m[3],m[0],m[1],m[2],m[4]))
for f in sys.argv[1:]: L(f)
