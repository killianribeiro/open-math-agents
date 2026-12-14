
import numpy as np, itertools
def rho_pairs(Y):
    """Y: complex array of 36 inverted points (a at origin). returns dict (i,j)->distance of line ij from origin"""
    n=len(Y); I,J=np.triu_indices(n,1)
    p=Y[I];q=Y[J]
    c=np.abs((p.conjugate()*q).imag)
    return I,J,c/np.abs(p-q)
def jac_rho(Y,I,J):
    n=len(Y); m=len(I)
    P=np.stack([Y.real,Y.imag],1)
    p=P[I];q=P[J]
    cs=p[:,0]*q[:,1]-p[:,1]*q[:,0]; s=np.sign(cs); c=np.abs(cs)
    dv=p-q; d=np.linalg.norm(dv,axis=1)
    gp=np.stack([q[:,1],-q[:,0]],1)*(s/d)[:,None]-(c/d**3)[:,None]*dv
    gq=np.stack([-p[:,1],p[:,0]],1)*(s/d)[:,None]+(c/d**3)[:,None]*dv
    Jm=np.zeros((m,2*n))
    r=np.arange(m)
    Jm[r,2*I]=gp[:,0];Jm[r,2*I+1]=gp[:,1]
    Jm[r,2*J]=gq[:,0];Jm[r,2*J+1]=gq[:,1]
    return Jm
def classes(rho,tol=1e-9):
    o=np.argsort(rho); cl=[]; cur=[o[0]]
    for i in o[1:]:
        if abs(rho[i]-rho[cur[-1]])<=tol*max(rho[i],1e-300): cur.append(i)
        else: cl.append(cur);cur=[i]
    cl.append(cur); return cl
def value(Y,tol=1e-9,ret=False):
    I,J,rho=rho_pairs(Y)
    cl=classes(rho,tol)
    EX=0;d2=0;det=[]
    for c in cl:
        k=len(c)
        deg={}
        for e in c:
            deg[I[e]]=deg.get(I[e],0)+1;deg[J[e]]=deg.get(J[e],0)+1
        dd=sum(1 for v in deg.values() if v>=2)
        d2+=dd
        if k>12: EX+=k*(k-12)
        det.append((k,dd))
    L=EX+21*d2
    return (L,EX,d2,det) if ret else L
