import sys, json, numpy as np, itertools, random
from lib import *
# mode: n m trials seed  -> m edge-disjoint Hamiltonian cycles (class 1 = identity)
n=int(sys.argv[1]); m=int(sys.argv[2]); trials=int(sys.argv[3]); seed=int(sys.argv[4])
rnd=random.Random(seed)
def rand_disjoint(n,m):
    used=set((min(i,(i+1)%n),max(i,(i+1)%n)) for i in range(n))
    cyc=[hamcycle(list(range(n)))]
    for k in range(m-1):
        for att in range(20000):
            o=[0]+rnd.sample(range(1,n),n-1)
            es=[(min(a,b),max(a,b)) for a,b in hamcycle(o)]
            if not used.intersection(es): break
        else: return None
        used|=set(es); cyc.append(hamcycle(o))
    return cyc
best=None
for t in range(trials):
    cl=rand_disjoint(n,m)
    if cl is None: continue
    r=solve(n,cl,seed*1000+t)
    out=dict(t=t,eq=r['eq'],mins=r['mins'],minq=r['minq'],rho=[round(v,4) for v in r['rho']])
    print(json.dumps(out),flush=True)
    if r['eq']<1e-9 and r['mins']>5e-4 and r['minq']>5e-4:
        json.dump(dict(classes=cl,**r),open(f"found_{n}_{m}_{seed}_{t}.json","w"))
