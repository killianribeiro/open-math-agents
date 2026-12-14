
import numpy as np, sys, itertools, time
from scipy.optimize import least_squares
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 0)
N=36
steps=[int(s) for s in sys.argv[1].split(',')]  # Hamiltonian cycles i -> i+s (gcd(s,36)=1)
cycles=[]
for s in steps:
    order=[(s*i)%N for i in range(N)]
    cycles.append([(order[i],order[(i+1)%N]) for i in range(N)])
def cc(y,z):
    # circumcentre of 0,y,z
    d=2*(y[0]*z[1]-y[1]*z[0])
    ny=y@y; nz=z@z
    return np.array([(z[1]*ny-y[1]*nz)/d,(y[0]*nz-z[0]*ny)/d])
def res(v):
    P=v[:2*N].reshape(N,2); R=v[2*N:]
    out=[]
    for j,cy in enumerate(cycles):
        for (i,k) in cy:
            o=cc(P[i],P[k]); out.append((o@o)/R[j]**2-1)
    # gauge: fix P0=(1,0)
    out.append((P[0,0]-1)*10); out.append(P[0,1]*10)
    return np.array(out)
def gp(P):
    # min normalized collinearity among {0}uP and concyclicity
    Q=np.vstack([[0,0],P]); n=len(Q); sc=np.abs(Q).max()
    mc=1e9
    for a,b,c in itertools.combinations(range(n),3):
        u=Q[b]-Q[a]; w=Q[c]-Q[a]
        mc=min(mc,abs(u[0]*w[1]-u[1]*w[0])/(np.linalg.norm(u)*np.linalg.norm(w)))
    mq=1e9
    Z=Q[:,0]+1j*Q[:,1]
    for a,b,c,d in itertools.combinations(range(n),4):
        cr=(Z[a]-Z[c])*(Z[b]-Z[d])/((Z[a]-Z[d])*(Z[b]-Z[c]))
        mq=min(mq,abs(cr.imag)/abs(cr))
    return mc,mq
best=[]
t0=time.time()
mode=sys.argv[3] if len(sys.argv)>3 else 'rand'
for trial in range(int(sys.argv[4]) if len(sys.argv)>4 else 40):
    if mode=='rand':
        P=rng.normal(size=(N,2))*rng.uniform(0.5,2,size=(N,1))
    else:
        eps=float(mode)
        ang=2*np.pi*np.arange(N)/N
        P=np.c_[np.cos(ang),np.sin(ang)]*(1+eps*rng.normal(size=(N,1)))+eps*rng.normal(size=(N,2))
    P=P/np.linalg.norm(P[0]); 
    th=np.arctan2(P[0,1],P[0,0]); Rm=np.array([[np.cos(th),np.sin(th)],[-np.sin(th),np.cos(th)]]); P=P@Rm.T
    R0=[np.median([np.linalg.norm(cc(P[i],P[k])) for i,k in cy]) for cy in cycles]
    v0=np.r_[P.ravel(),R0]
    try:
        sol=least_squares(res,v0,method='lm',xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=4000)
    except Exception as e:
        continue
    r=np.abs(sol.fun).max()
    if r<1e-10:
        P=sol.x[:2*N].reshape(N,2)
        mc,mq=gp(P)
        print(trial,'res',r,'collin',mc,'concyc',mq,flush=True)
    else:
        print(trial,'fail',r,flush=True)
print('time',time.time()-t0)
