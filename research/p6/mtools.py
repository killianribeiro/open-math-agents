
import numpy as np, itertools, sys, math
def R2(a,b,c):
    ab=np.sum((a-b)**2,-1); bc=np.sum((b-c)**2,-1); ca=np.sum((c-a)**2,-1)
    cr=(b[...,0]-a[...,0])*(c[...,1]-a[...,1])-(b[...,1]-a[...,1])*(c[...,0]-a[...,0])
    return ab*bc*ca/(4*cr**2)
def M_of(X,tol=1e-8):
    n=len(X); M=0
    for i,j in itertools.combinations(range(n),2):
        others=[k for k in range(n) if k not in(i,j)]
        r=R2(X[others],X[i][None,:],X[j][None,:])
        r=np.sort(r)
        rel=np.diff(r)/r[1:]
        M+=int(np.sum(rel<tol))
    return M
def gp_check(X):
    n=len(X); bad3=0; bad4=0
    for i,j,k in itertools.combinations(range(n),3):
        a,b,c=X[i],X[j],X[k]
        if abs((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]))<1e-9: bad3+=1
    # concyclic: 4 points
    L=np.c_[X[:,0]**2+X[:,1]**2, X, np.ones(n)]
    for q in itertools.combinations(range(n),4):
        if abs(np.linalg.det(L[list(q)]))<1e-9*max(1,np.abs(L[list(q)]).max()**3): bad4+=1
    return bad3,bad4
def maxcentrefree(X,tol=1e-8):
    # max over rectangular conics through 4-sets of X: number of points on conic, and centre-free size (n - #symmetric pairs)
    n=len(X); best=0; seen=set()
    V=np.c_[X[:,0]**2-X[:,1]**2, 2*X[:,0]*X[:,1], X[:,0], X[:,1], np.ones(n)]
    for q in itertools.combinations(range(n),4):
        A=V[list(q)]
        u,s,vt=np.linalg.svd(A)
        if s[-1]<1e-9*s[0]: continue  # orthocentric / degenerate pencil
        c=vt[-1]; vals=np.abs(V@c)/np.linalg.norm(c)/np.maximum(1,np.abs(V).max(1))
        on=tuple(np.nonzero(vals<tol)[0])
        if on in seen: continue
        seen.add(on)
        Aa,Bb,D,E,F=c
        if abs(Aa)+abs(Bb)<1e-12: continue
        cen=np.array([-(Aa*D+Bb*E),Aa*E-Bb*D])/(2*(Aa*Aa+Bb*Bb))
        P=X[list(on)]; pairs=0; used=set()
        for s1,s2 in itertools.combinations(range(len(on)),2):
            if np.linalg.norm(P[s1]+P[s2]-2*cen)<1e-7 and s1 not in used and s2 not in used: pairs+=1; used|={s1,s2}
        best=max(best,len(on)-pairs)
    return best
