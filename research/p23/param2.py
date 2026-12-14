
import numpy as np, sys, json, itertools
from twocycles import gp
n=int(sys.argv[3]) if len(sys.argv)>3 else 36
seed=int(sys.argv[1]); trials=int(sys.argv[2]); rng=np.random.default_rng(seed)
# class 1 exact: o_j = (cos t_j, sin t_j) (r=1), y_j = o_j + o_{j+1}; t_0 = 0 gauge.
# class 2 order s, centre u: eqs |Q_j|^2-2<u,Q_j>=0 j=1..n-1 ; Q_n=0. unknowns t_1..t_{n-1}, u (2): n+1 ; eqs n+1.
def F(p,s):
    t=np.r_[0.0,p[:n-1]]; u=p[n-1:]
    O=np.c_[np.cos(t),np.sin(t)]; Y=O+np.roll(O,-1,axis=0)
    sg=(-1.0)**np.arange(n)
    Qs=np.cumsum(sg[:,None]*Y[s],axis=0)  # Q_1..Q_n
    R=np.r_[(Qs[:-1]**2).sum(1)-2*Qs[:-1]@u, Qs[-1]]
    return R,Y
def jac(p,s,h=1e-7):
    R0,_=F(p,s); J=np.zeros((len(R0),len(p)))
    for k in range(len(p)):
        q=p.copy(); q[k]+=h; J[:,k]=(F(q,s)[0]-R0)/h
    return J
good=[]
for tr in range(trials):
    s=[int(v) for v in rng.permutation(n)]
    p=np.r_[np.sort(rng.uniform(0,2*np.pi,n-1)), rng.normal(size=2)]
    ok=False
    for it in range(200):
        R,Y=F(p,s); nr=np.linalg.norm(R)
        if nr<1e-13: ok=True; break
        J=jac(p,s)
        try: d=np.linalg.lstsq(J,-R,rcond=None)[0]
        except Exception: break
        a=1.0
        while a>1e-4:
            if np.linalg.norm(F(p+a*d,s)[0])<nr: break
            a/=2
        p=p+a*d
    if ok:
        # Newton polish with analytic-ish fd jac done; evaluate
        R,Y=F(p,s)
        dmin=min(np.linalg.norm(Y[i]-Y[j]) for i,j in itertools.combinations(range(n),2))
        ymin=np.linalg.norm(Y,axis=1).min()
        r2=np.linalg.norm(p[n-1:])
        out=dict(tr=tr,res=float(np.linalg.norm(R)),dmin=float(dmin),ymin=float(ymin),r2=float(r2))
        if dmin>1e-4 and ymin>1e-4 and abs(r2-1)>1e-6:
            mc,mq=gp(Y); out.update(mincol=float(mc),minconc=float(mq))
            np.save(f"par_{n}_{seed}_{tr}.npy",p); json.dump(s,open(f"par_{n}_{seed}_{tr}.json","w"))
        print(json.dumps(out),flush=True)
    else:
        print(json.dumps(dict(tr=tr,fail=float(nr))),flush=True)
