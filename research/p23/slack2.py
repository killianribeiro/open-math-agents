
import numpy as np, sys, json, itertools
from twocycles import gp
seed=int(sys.argv[1]); trials=int(sys.argv[2]); n=int(sys.argv[3]); dl=float(sys.argv[4]) if len(sys.argv)>4 else 0.05
rng=np.random.default_rng(seed)
pairs=list(itertools.combinations(range(n),2)); P=len(pairs); I=np.array([a for a,b in pairs]); Jx=np.array([b for a,b in pairs])
def F(p,s):
    t=np.r_[0.0,p[:n-1]]; u=p[n-1:n+1]; w=p[n+1:]
    O=np.c_[np.cos(t),np.sin(t)]; Y=O+np.roll(O,-1,axis=0)
    sg=(-1.0)**np.arange(n)
    Qs=np.cumsum(sg[:,None]*Y[s],axis=0)
    R1=np.r_[(Qs[:-1]**2).sum(1)-2*Qs[:-1]@u, Qs[-1]]
    d2=((Y[I]-Y[Jx])**2).sum(1); y2=(Y**2).sum(1); rr=(u@u-1)**2
    R2=np.r_[d2, y2, rr]-np.r_[np.full(P,dl**2),np.full(n,dl**2),dl**2]-w**2
    return np.r_[R1,R2],Y
def jac(p,s,h=1e-7):
    R0,_=F(p,s); J=np.zeros((len(R0),len(p)))
    for k in range(n+1):
        q=p.copy(); q[k]+=h; J[:,k]=(F(q,s)[0]-R0)/h
    w=p[n+1:]; J[n+1:, n+1:]=np.diag(-2*w)  # slack part exact
    return J
for tr in range(trials):
    s=[int(v) for v in rng.permutation(n)] if len(sys.argv)<6 else [(int(sys.argv[5])*i)%n for i in range(n)]
    p0=np.r_[np.sort(rng.uniform(0,2*np.pi,n-1)), rng.normal(size=2)]
    R,_=F(np.r_[p0,np.zeros(P+n+1)],s); w0=np.sqrt(np.maximum(R[n+1:]+0,0)+1e-3)
    p=np.r_[p0,w0]; lam=1e-2; ok=False
    R,_=F(p,s); f=R@R
    for it in range(600):
        J=jac(p,s); A=J.T@J; g=J.T@R
        d=-np.linalg.solve(A+lam*np.eye(len(p)),g)
        R2,_=F(p+d,s); f2=R2@R2
        if f2<f: p,R,f=p+d,R2,f2; lam=max(lam/3,1e-14)
        else: lam*=5
        if f<1e-26: ok=True; break
        if lam>1e10: break
    R,Y=F(p,s)
    out=dict(tr=tr,f=float(f))
    if ok:
        mc,mq=gp(Y); out.update(r2=float(np.linalg.norm(p[n-1:n+1])),mincol=float(mc),minconc=float(mq),dmin=float(min(np.linalg.norm(Y[a]-Y[b]) for a,b in pairs)))
        np.save(f"sl_{n}_{seed}_{tr}.npy",p); json.dump(s,open(f"sl_{n}_{seed}_{tr}.json","w"))
    print(json.dumps(out),flush=True)
