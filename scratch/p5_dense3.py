
import sys; sys.path.insert(0,'/workspace/p5/scratch')
from p5_dense import *
import time
for k in [3,5,6]:
    best=9
    for seed in range(6):
        t=time.time()
        rng=np.random.default_rng(100*k+seed)
        specs=[]
        for v in range(k):
            others=[i for i in range(37) if i!=v]; rng.shuffle(others)
            specs.append((v,[(others[2*i],others[2*i+1]) for i in range(13)]))
        def F(x):
            P=x[:74].reshape(37,2)
            return np.array([logR(P,v,b,c)-x[74+j] for j,(v,pairs) in enumerate(specs) for (b,c) in pairs])
        x0=np.r_[rng.normal(size=74), np.zeros(k)]
        x,f=lm(F,x0,iters=600); res=np.abs(f).max(); best=min(best,res)
        if res<1e-10:
            P=x[:74].reshape(37,2); P=P/np.abs(P).max(); col,cyc=gp(P); e=evaluate(P,tol=1e-7,full=False)
            print(k,seed,'SOLVED res %.1e col %.1e cyc %.1e EX %d N %d'%(res,col,cyc,e['EX'],e['N']),flush=True); break
        print(k,seed,'res %.1e'%res, '%.0fs'%(time.time()-t),flush=True)
