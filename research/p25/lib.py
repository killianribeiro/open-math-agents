# Prover 25: max number of tangential-polygon classes at a vertex, small analogues.
# Inverted plane (a -> O): class = set of edges whose line is at distance rho_k from O.
import numpy as np, itertools, sys, json
from scipy.optimize import least_squares

def gpmeas(P):
    """P includes O as row 0. returns (min |sin| over triples, min normalised concyclic det over quads)"""
    m=len(P)
    T=np.array(list(itertools.combinations(range(m),3)))
    a=P[T[:,1]]-P[T[:,0]]; b=P[T[:,2]]-P[T[:,0]]; c=P[T[:,2]]-P[T[:,1]]
    cr=np.abs(a[:,0]*b[:,1]-a[:,1]*b[:,0])
    na=np.linalg.norm(a,axis=1); nb=np.linalg.norm(b,axis=1); nc=np.linalg.norm(c,axis=1)
    # sine of largest angle -> use cr/(product of two longest sides)
    s=cr/np.maximum.reduce([na*nb,na*nc,nb*nc])
    Q=np.array(list(itertools.combinations(range(m),4)))
    L=np.c_[P,(P**2).sum(1),np.ones(m)]
    d=np.abs(np.linalg.det(L[Q]))
    pts=P[Q]; ds=np.ones(len(Q))
    for x,y in itertools.combinations(range(4),2): ds=ds*np.linalg.norm(pts[:,x]-pts[:,y],axis=1)
    q=d/ds**(2/3)
    return s,q

def make(n,classes,delta=1e-3,wgp=1.0):
    m=len(classes)
    E=[(k,i,j) for k,c in enumerate(classes) for (i,j) in c]
    K=np.array([e[0] for e in E]); I=np.array([e[1] for e in E]); J=np.array([e[2] for e in E])
    def unpack(x):
        p=np.r_[x[0],0.0,x[1:2*n-1]].reshape(n,2)
        rho=np.r_[1.0,x[2*n-1:]]
        return p,rho
    def res(x):
        p,rho=unpack(x)
        u=p[I]; v=p[J]
        cr=np.abs(u[:,0]*v[:,1]-u[:,1]*v[:,0]); dl=np.linalg.norm(u-v,axis=1)
        r1=cr/dl/rho[K]-1.0
        P=np.vstack([np.zeros(2),p]); P=P/np.max(np.linalg.norm(P,axis=1))
        s,q=gpmeas(P)
        r2=wgp*np.maximum(0,delta-s)/delta; r3=wgp*np.maximum(0,delta-q)/delta
        return np.r_[r1,r2,r3]
    return res,unpack,len(E)

def solve(n,classes,seed,delta=1e-3,iters=4000):
    rng=np.random.default_rng(seed)
    res,unpack,ne=make(n,classes,delta)
    m=len(classes)
    x0=np.r_[rng.normal(size=2*n-1)*2, np.exp(rng.normal(size=m-1)*0.3)]
    # rescale so that rho_1=1 roughly consistent: compute initial distances
    sol=least_squares(res,x0,method='trf',max_nfev=iters,xtol=1e-15,ftol=1e-15,gtol=1e-15)
    r=res(sol.x)
    p,rho=unpack(sol.x)
    P=np.vstack([np.zeros(2),p]); P=P/np.max(np.linalg.norm(P,axis=1))
    s,q=gpmeas(P)
    return dict(eq=float(np.sqrt((r[:ne]**2).sum())),mins=float(s.min()),minq=float(q.min()),rho=rho.tolist(),x=sol.x.tolist())

def hamcycle(order): return [(order[i],order[(i+1)%len(order)]) for i in range(len(order))]
