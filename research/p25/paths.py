# (paths.py: same as even.py but classes 2.. are Hamiltonian PATHS: no closure, centres c_0..c_n)
# Even n: class 1 chord chain o_k on unit circle, x_k=o_k+o_{k+1} (a=0). Class with order s: centres
# c_0 free, c_{j+1} = x_{s j} - c_j ; conditions: closure c_n = c_0 (i.e. alternating sum 0) and |c_j| = |c_0|.
import numpy as np, sys, json, time
from lib import gpmeas
from scipy.optimize import least_squares
n=int(sys.argv[1]); orders=json.loads(sys.argv[2]); trials=int(sys.argv[3]); seed=int(sys.argv[4]); tmax=float(sys.argv[5]); delta=float(sys.argv[6])
m=len(orders); rng=np.random.default_rng(seed); T0=time.time()
def unpack(x):
    th=np.r_[0.0,x[:n-1]]; o=np.exp(1j*th); X=o+np.roll(o,-1)
    cs=[x[n-1+2*k]+1j*x[n+2*k] for k in range(m)]
    return o,X,cs
def eqs(x):
    o,X,cs=unpack(x); out=[]; rad=[1.0]
    for s,c0 in zip(orders,cs):
        c=[c0]
        for j in range(n-1): c.append(X[s[j]]-c[-1])
        c=np.array(c); out+=list(np.abs(c[1:n])**2-abs(c0)**2); rad.append(abs(c0))
    return np.array(out),X,np.array(rad)
def R(x):
    e,X,rad=eqs(x)
    P=np.vstack([np.zeros(2),np.c_[X.real,X.imag]]); P=P/np.max(np.linalg.norm(P,axis=1)); s,q=gpmeas(P)
    dr=np.abs(rad[:,None]-rad[None,:])[np.triu_indices(len(rad),1)]
    pen=np.r_[np.maximum(0,delta-s),np.maximum(0,delta-q),np.maximum(0,delta-dr)]/delta
    return np.r_[e*10,pen]
res=[]
while time.time()-T0<tmax and len(res)<trials:
    x0=np.r_[np.sort(rng.uniform(0,2*np.pi,n-1)), rng.normal(size=2*m)]
    sol=least_squares(R,x0,method='trf',xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=2000)
    e,X,rad=eqs(sol.x); P=np.vstack([np.zeros(2),np.c_[X.real,X.imag]]); P=P/np.max(np.linalg.norm(P,axis=1)); s,q=gpmeas(P)
    res.append((float(np.linalg.norm(e)),float(s.min()),float(q.min()),rad.tolist(),sol.x.tolist()))
res.sort(key=lambda z:z[0]); ok=[z for z in res if z[0]<1e-10 and z[1]>delta/2 and z[2]>delta/2]
print(n,orders,'trials',len(res),'GP solutions',len(ok))
for z in res[:4]: print(' eq %.3e mins %.2e minq %.2e radii %s'%(z[0],z[1],z[2],[round(v,5) for v in z[3]]))
json.dump(dict(n=n,orders=orders,ok=ok,best=res[:10]),open('paths_%d_%d_%d.json'%(n,m,seed),'w'))
