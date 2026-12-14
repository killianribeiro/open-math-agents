# Odd n: class 1 = chord chain o_k = e^{i th_k}, x_k = o_k + o_{k+1} (a = 0, r = 1).
# Another Hamiltonian class with cyclic order s has centres o'_j = (1/2) sum_i (-1)^i x_{s(j+i)}  (odd cycle, prover 23)
# = (1/2) C_s o ; the class exists iff |o'_j| is independent of j.
import numpy as np, itertools, sys, json, random, time
from lib import gpmeas
from scipy.optimize import least_squares
def coef(s,n):
    C=np.zeros((n,n))
    for j in range(n):
        for i in range(n):
            k=s[(j+i)%n]; sg=(-1)**i
            C[j,k]+=sg; C[j,(k+1)%n]+=sg
    return C/2
def residual(th,Cs,n):
    o=np.exp(1j*np.r_[0.0,th])
    out=[]
    for C in Cs:
        v=np.abs(C@o)**2; out.append(v[1:]-v[0])
    return np.concatenate(out)
def points(th):
    o=np.exp(1j*np.r_[0.0,th]); x=o+np.roll(o,-1); return np.c_[x.real,x.imag]
def check(th,Cs,n):
    X=points(th); P=np.vstack([np.zeros(2),X]); P=P/np.max(np.linalg.norm(P,axis=1)); s,q=gpmeas(P)
    o=np.exp(1j*np.r_[0.0,th]); radii=[1.0]+[float(np.abs(C@o)[0]) for C in Cs]
    return float(s.min()),float(q.min()),radii
def run(n,orders,trials,seed,tmax=600):
    rng=np.random.default_rng(seed); Cs=[coef(s,n) for s in orders]; T0=time.time(); sols=[]
    for t in range(trials):
        if time.time()-T0>tmax: break
        th0=np.sort(rng.uniform(0,2*np.pi,n-1))
        meth='lm' if len(Cs)*(n-1)>=n-1 else 'trf'
        sol=least_squares(lambda th: residual(th,Cs,n),th0,method=meth,xtol=1e-15,ftol=1e-15,max_nfev=2000)
        eq=float(np.linalg.norm(sol.fun)); mc,mq,rad=check(sol.x,Cs,n)
        sols.append(dict(eq=eq,mins=mc,minq=mq,radii=rad,th=sol.x.tolist()))
    return sols
if __name__=='__main__':
    n=int(sys.argv[1]); orders=json.loads(sys.argv[2]); trials=int(sys.argv[3]); seed=int(sys.argv[4])
    sols=run(n,orders,trials,seed,float(sys.argv[5]) if len(sys.argv)>5 else 600)
    conv=[s for s in sols if s['eq']<1e-10]
    good=[s for s in conv if s['mins']>1e-4 and s['minq']>1e-4 and min(np.diff(sorted(s['radii'])))>1e-4]
    print(n,orders,'trials',len(sols),'conv',len(conv),'gp',len(good))
    print('best eq',sorted(s['eq'] for s in sols)[:3])
    # among converged: distribution of min GP
    for s in sorted(conv,key=lambda s:-min(s['mins'],s['minq']))[:5]: print(' conv mins %.2e minq %.2e radii %s'%(s['mins'],s['minq'],[round(r,5) for r in s['radii']]))
    json.dump(dict(n=n,orders=orders,good=good,conv=conv[:50]),open('odd_%d_%s.json'%(n,abs(hash(str(orders)))%10**6),'w'))
