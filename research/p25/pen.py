import numpy as np, sys, json, time
from odd import coef, residual, check, points
from lib import gpmeas
from scipy.optimize import least_squares
n=int(sys.argv[1]); orders=json.loads(sys.argv[2]); trials=int(sys.argv[3]); seed=int(sys.argv[4]); tmax=float(sys.argv[5]); delta=float(sys.argv[6]) if len(sys.argv)>6 else 1e-2
rng=np.random.default_rng(seed); Cs=[coef(s,n) for s in orders]; T0=time.time()
def R(th):
    r=residual(th,Cs,n)
    X=points(th); P=np.vstack([np.zeros(2),X]); P=P/np.max(np.linalg.norm(P,axis=1)); s,q=gpmeas(P)
    o=np.exp(1j*np.r_[0.0,th]); rad=np.array([1.0]+[np.abs(C@o)[0] for C in Cs])
    dr=np.abs(rad[:,None]-rad[None,:])[np.triu_indices(len(rad),1)]
    pen=np.r_[np.maximum(0,delta-s),np.maximum(0,delta-q),np.maximum(0,delta-dr)]/delta
    return np.r_[r*10,pen]
res=[]
for t in range(trials):
    if time.time()-T0>tmax: break
    th0=np.sort(rng.uniform(0,2*np.pi,n-1))
    sol=least_squares(R,th0,method='trf',xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=3000)
    eq=float(np.linalg.norm(residual(sol.x,Cs,n))); mc,mq,rad=check(sol.x,Cs,n)
    res.append((eq,mc,mq,rad,sol.x.tolist()))
res.sort(key=lambda z:z[0])
ok=[z for z in res if z[0]<1e-10 and z[1]>delta/2 and z[2]>delta/2]
print(n,orders,'trials',len(res),'GP solutions',len(ok))
for z in res[:4]: print(' eq %.3e mins %.2e minq %.2e radii %s'%(z[0],z[1],z[2],[round(v,5) for v in z[3]]))
json.dump(dict(n=n,orders=orders,ok=ok,best=res[:10]),open('pen_%d_%d_%d.json'%(n,len(orders),seed),'w'))
