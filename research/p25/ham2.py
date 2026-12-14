import sys, json, numpy as np, random, time
from lib import gpmeas, hamcycle
from fast import make_eq
from scipy.optimize import least_squares
n=int(sys.argv[1]); m=int(sys.argv[2]); trials=int(sys.argv[3]); seed=int(sys.argv[4]); mode=sys.argv[5] if len(sys.argv)>5 else 'rand'
tmax=float(sys.argv[6]) if len(sys.argv)>6 else 1e9
rnd=random.Random(seed); rng=np.random.default_rng(seed); T0=time.time()
def rand_disjoint():
    used=set((min(i,(i+1)%n),max(i,(i+1)%n)) for i in range(n)); cyc=[hamcycle(list(range(n)))]
    for k in range(m-1):
        for att in range(20000):
            o=[0]+rnd.sample(range(1,n),n-1); es=[(min(a,b),max(a,b)) for a,b in hamcycle(o)]
            if not used.intersection(es): break
        else: return None
        used|=set(es); cyc.append(hamcycle(o))
    return cyc
stats=dict(conv=0,gp=0,trials=0); bests=[]
for t in range(trials):
    if time.time()-T0>tmax: break
    if mode=='rand': cl=rand_disjoint()
    else:
        ss=[1]+[int(v) for v in mode.split(':')[1].split(',')]; cl=[hamcycle([(s*i)%n for i in range(n)]) for s in ss]
    if cl is None: continue
    res,unpack,ne=make_eq(n,cl)
    x0=np.r_[rng.normal(size=2*n-1)*2, np.exp(rng.normal(size=m-1)*0.3)]
    try: sol=least_squares(res,x0,method='lm',max_nfev=1500,xtol=1e-15,ftol=1e-15)
    except Exception as e: continue
    stats['trials']+=1
    eq=float(np.sqrt((sol.fun**2).sum()))
    p,rho=unpack(sol.x); P=np.vstack([np.zeros(2),p]); P=P/np.max(np.linalg.norm(P,axis=1)); s,q=gpmeas(P)
    bests.append((eq,float(s.min()),float(q.min())))
    if eq<1e-10:
        stats['conv']+=1
        if s.min()>1e-4 and q.min()>1e-4 and np.all(np.abs(np.diff(np.sort(rho)))>1e-4):
            stats['gp']+=1
            json.dump(dict(classes=cl,rho=rho.tolist(),p=p.tolist(),mins=float(s.min()),minq=float(q.min())),open(f"found_{n}_{m}_{seed}_{t}.json","w"))
bests.sort()
print(n,m,mode,json.dumps(stats),'best(eq,sin,conc)',[tuple(round(v,6) for v in b) for b in bests[:3]],flush=True)
