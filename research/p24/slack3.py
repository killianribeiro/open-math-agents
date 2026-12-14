# P24: m prescribed 36-cycle classes (m=2 baseline, m=3 the key question) with P23-style separation slack
# (pair distances >= dl, |y| in [dl,1/dl]) + Levenberg-Marquardt, so the solver cannot collapse to coincident points.
import numpy as np, sys, json, time
sys.path.insert(0,'../p17')
from lib import rho_pairs, jac_rho, value
from build import gp_margin, polish
n=36
I,J=np.triu_indices(n,1); P=len(I)
eid={(int(i),int(j)):e for e,(i,j) in enumerate(zip(I,J))}
E=lambda i,j:eid[(min(i,j),max(i,j))]
def resid(x,cls,dl):
    Y=x[0:2*n:2]+1j*x[1:2*n:2]; w=x[2*n:]
    _,_,rho=rho_pairs(Y)
    r=[]
    for c in cls: r+=list(rho[c[1:]]/rho[c[0]]-1)
    d2=np.abs(Y[I]-Y[J])**2; y2=np.abs(Y)**2
    s=np.r_[d2-dl**2, y2-dl**2, 1/dl**2-y2]-w**2
    return np.r_[np.array(r),s],Y,rho
def jacob(x,cls,dl):
    Y=x[0:2*n:2]+1j*x[1:2*n:2]; w=x[2*n:]
    _,_,rho=rho_pairs(Y); Jm=jac_rho(Y,I,J)
    rows=[]
    for c in cls:
        for e in c[1:]: rows.append(Jm[e]/rho[c[0]]-rho[e]/rho[c[0]]**2*Jm[c[0]])
    A=np.zeros((len(rows)+P+2*n,2*n+len(w)))
    A[:len(rows),:2*n]=np.array(rows)
    k=len(rows); D=Y[I]-Y[J]
    r_=np.arange(P)
    A[k+r_,2*I]=2*D.real;A[k+r_,2*I+1]=2*D.imag;A[k+r_,2*J]=-2*D.real;A[k+r_,2*J+1]=-2*D.imag
    k2=k+P; ar=np.arange(n)
    A[k2+ar,2*ar]=2*Y.real;A[k2+ar,2*ar+1]=2*Y.imag
    A[k2+n+ar,2*ar]=-2*Y.real;A[k2+n+ar,2*ar+1]=-2*Y.imag
    A[k:,2*n:]=np.diag(-2*w)
    return A
def solve(Y0,cls,dl,its=1000):
    r0,_,_=resid(np.r_[np.c_[Y0.real,Y0.imag].ravel(),np.zeros(P+2*n)],cls,dl)
    w0=np.sqrt(np.maximum(r0[-(P+2*n):],0)+1e-4)
    x=np.r_[np.c_[Y0.real,Y0.imag].ravel(),w0]
    R,_,_=resid(x,cls,dl); f=R@R; lam=1e-2
    for it in range(its):
        A=jacob(x,cls,dl); g=A.T@R; H=A.T@A
        d=-np.linalg.solve(H+lam*np.diag(np.diag(H)+1e-9),g)
        R2,_,_=resid(x+d,cls,dl); f2=R2@R2
        if f2<f: x,R,f=x+d,R2,f2; lam=max(lam/3,1e-12)
        else: lam*=4
        if f<1e-24 or lam>1e10: break
    return x[:2*n:2]+1j*x[1:2*n:2],f
if __name__=='__main__':
    m=int(sys.argv[1]); seed=int(sys.argv[2]); T=float(sys.argv[3]); dl=float(sys.argv[4]) if len(sys.argv)>4 else 0.05
    rng=np.random.default_rng(seed); t0=time.time(); best=None; tries=0
    while time.time()-t0<T:
        tries+=1
        phi=np.sort(rng.uniform(0,2*np.pi,n)); a=phi;b=np.roll(phi,-1);b[-1]+=2*np.pi
        Y0=np.exp(1j*(a+b)/2)/np.maximum(np.cos((b-a)/2),0.3)
        cls=[[E(k,(k+1)%n) for k in range(n)]]
        used=set(cls[0])
        while len(cls)<m:
            p=rng.permutation(n); c=[E(p[k],p[(k+1)%n]) for k in range(n)]
            if used&set(c): continue
            cls.append(c); used|=set(c)
        Y,f=solve(Y0,cls,dl)
        if f>1e-20:
            print(json.dumps(dict(tr=tries,f=float(f))),flush=True); continue
        Yp,r=polish(Y,cls,I,J,iters=20)
        col,cc=gp_margin(Yp); L=value(Yp,1e-9,ret=True)
        print(json.dumps(dict(tr=tries,f=float(f),res=float(r),col=float(col),cc=float(cc),L=int(L[0]),EX=int(L[1]),D=int(L[2]))),flush=True)
        if min(col,cc)>1e-8 and (best is None or L[0]>best): best=L[0]; np.save('sl3_m%d_%d.npy'%(m,seed),Yp)
