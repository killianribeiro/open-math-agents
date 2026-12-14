# P24: two (or more) prescribed long classes from generic starts: cycle1 = tangential 36-gon, class2 = cycle/path on a
# permutation (random or step-j star of cycle1), class3 optional. Polish (Gauss-Newton), check gp, value.
import numpy as np, sys, multiprocessing as mp, time
sys.path.insert(0,'../p17')
from lib import rho_pairs, value
from build import polish, gp_margin
n=36
def tangential(rng,jit):
    phi=np.sort(2*np.pi*(np.arange(n)+jit*rng.uniform(-0.5,0.5,n))/n)
    a=phi; b=np.roll(phi,-1); b[-1]+=2*np.pi
    return np.exp(1j*(a+b)/2)/np.cos((b-a)/2)
def job(args):
    mode,seed,T=args
    rng=np.random.default_rng(seed)
    best=None; cnt=[0,0,0,None]
    t0=time.time()
    I=J=None
    while time.time()-t0<T:
        Y=tangential(rng,rng.uniform(0.2,0.95))
        if I is None:
            I,J,_=rho_pairs(Y); eid={(int(i),int(j)):e for e,(i,j) in enumerate(zip(I,J))}
            E=lambda i,j:eid[(min(i%n,j%n),max(i%n,j%n))]
        c1=[E(k,k+1) for k in range(n)]
        cls=[c1]
        kind=mode.split('_')
        for spec in kind:
            if spec=='rand':
                p=rng.permutation(n); c=[E(p[k],p[(k+1)%n]) for k in range(n)]
                if len(set(c)&set(sum(cls,[]))): continue
                cls.append(c)
            elif spec.startswith('s'):
                j=int(spec[1:]); cls.append(sorted(set(E(k,k+j) for k in range(n))))
            elif spec.startswith('p'):  # random path of given length
                L_=int(spec[1:]); p=rng.permutation(n); c=[E(p[k],p[k+1]) for k in range(L_)]
                if len(set(c)&set(sum(cls,[]))): continue
                cls.append(c)
        Y=Y*(1+0.05*rng.normal(size=n))
        Yp,r=polish(Y,cls,I,J,iters=80)
        cnt[0]+=1
        dmin=min(abs(Yp[i]-Yp[j]) for i in range(n) for j in range(i))
        if dmin>1e-3 and np.abs(Yp).max()<1e3 and (cnt[3] is None or r<cnt[3]): cnt[3]=float(r)
        if r>1e-12: continue
        cnt[1]+=1
        col,cc=gp_margin(Yp); m=min(col,cc)
        if m<1e-7: continue
        cnt[2]+=1
        L,EX,D,det=value(Yp,1e-9,ret=True)
        if best is None or L>best[0]:
            best=(int(L),int(EX),int(D),float(col),float(cc)); np.save('cyc_%s_%d.npy'%(mode,seed),Yp)
    return mode,seed,cnt,best
if __name__=='__main__':
    modes=sys.argv[2].split(','); T=float(sys.argv[3]); ns=int(sys.argv[4])
    jobs=[(m,s,T) for m in modes for s in range(ns)]
    with mp.Pool(int(sys.argv[1])) as p:
        for out in p.imap_unordered(job,jobs): print(out,flush=True)
