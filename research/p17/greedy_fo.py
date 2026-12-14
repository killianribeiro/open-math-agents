
import numpy as np, sys, random, time
sys.path.insert(0,'.')
from fo import *
G=np.load('G36.npy')
H=cross_grads(Y,[(i,i+18) for i in range(18)])
Gall=np.vstack([G,H])
cl=cls
def flat_value(B):
    M=Jm@B
    EX=0;d2=0;sizes=[]
    for c in cl:
        keys={}
        for e in c:
            keys.setdefault(tuple(np.round(M[e],7)),[]).append(e)
        for grp in keys.values():
            k=len(grp)
            if k>=2:
                deg={}
                for e in grp:
                    deg[I[e]]=deg.get(I[e],0)+1;deg[J[e]]=deg.get(J[e],0)+1
                d2+=sum(1 for v in deg.values() if v>=2)
                if k>12: EX+=k*(k-12)
                sizes.append(k)
    return EX+21*d2,EX,d2,sizes
def valid(B):
    GB=Gall@B
    return np.linalg.norm(GB,axis=1).min()>1e-7*np.linalg.norm(Gall,axis=1).max()
def restrict(B,r):
    # new basis of {B c : r.c=0}
    if np.linalg.norm(r)<1e-9: return None
    u,s,vt=np.linalg.svd(r[None,:])
    return B@vt[1:].T
def run(seed,ncand=150,verbose=False):
    rnd=random.Random(seed)
    B=np.eye(72)
    # remove trivial: keep them in B (they are in null of everything) 
    best=(0,None)
    while True:
        M=Jm@B
        cur=flat_value(B)[0]
        cands=[]
        for _ in range(ncand):
            c=rnd.choice(cl); e,f=rnd.sample(list(c),2)
            r=M[e]-M[f]
            B2=restrict(B,r)
            if B2 is None or B2.shape[1]<3: continue
            cands.append((e,f,B2))
        scored=[]
        for e,f,B2 in cands:
            if not valid(B2): continue
            v=flat_value(B2)[0]
            scored.append((v,e,f,B2))
        if not scored: break
        scored.sort(key=lambda t:-t[0])
        top=scored[0]
        # random among near-best to diversify
        pick=rnd.choice(scored[:3])
        B=pick[3]
        if verbose: print(B.shape[1],pick[0],flush=True)
        if pick[0]>best[0]: best=(pick[0],B)
    return best,B
if __name__=="__main__":
    t=time.time()
    seed=int(sys.argv[1]) if len(sys.argv)>1 else 0
    best,B=run(seed,verbose=True)
    print('best first-order value',best[0],'final dim',B.shape[1],flat_value(B)[1:],time.time()-t)
