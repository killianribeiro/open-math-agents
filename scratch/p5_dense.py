
import sys; sys.path.insert(0,'/workspace/p5/scratch')
from p5_eval import *
def logR(P,v,b,c):
    a=P[v];B=P[b];C=P[c]
    A=np.linalg.norm(B-C);Bb=np.linalg.norm(a-C);Cc=np.linalg.norm(a-B)
    ar=abs((B-a)[0]*(C-a)[1]-(B-a)[1]*(C-a)[0])/2
    return math.log(A*Bb*Cc/(4*ar))
def lm(F,x,iters=300):
    lam=1e-3; f=F(x); cost=f@f
    for it in range(iters):
        n=len(x); J=np.empty((len(f),n)); h=1e-7
        for i in range(n):
            xp=x.copy(); xp[i]+=h; J[:,i]=(F(xp)-f)/h
        A=J.T@J; g=J.T@f
        while True:
            dx=-np.linalg.solve(A+lam*np.diag(np.diag(A)+1e-12),g)
            fn=F(x+dx); cn=fn@fn
            if cn<cost: x=x+dx; f=fn; cost=cn; lam=max(lam/5,1e-12); break
            lam*=10
            if lam>1e12: return x,f
        if cost<1e-26: break
    return x,f
def attempt(k, seed, csize=13, verts=None):
    rng=np.random.default_rng(seed)
    specs=[]
    verts = verts if verts is not None else list(range(k))
    for v in verts:
        others=[i for i in range(37) if i!=v]; rng.shuffle(others)
        specs.append((v,[(others[2*i],others[2*i+1]) for i in range(csize)]))
    k=len(specs)
    def F(x):
        P=x[:74].reshape(37,2)
        return np.array([logR(P,v,b,c)-x[74+j] for j,(v,pairs) in enumerate(specs) for (b,c) in pairs])
    best=None
    for t in range(3):
        x0=np.r_[rng.normal(size=74), np.zeros(k)]
        x,f=lm(F,x0)
        res=np.abs(f).max()
        if best is None or res<best[0]: best=(res,x)
    res,x=best; P=x[:74].reshape(37,2); P=P/np.abs(P).max()
    col,cyc=gp(P)
    e=evaluate(P,tol=1e-7,full=False)
    return res,col,cyc,e
if __name__=='__main__':
    for k in [1,2,4,5,6,7,9]:
        res,col,cyc,e=attempt(k,k)
        print(k,'maxres %.1e'%res,'gp col %.1e cyc %.1e'%(col,cyc),'EX',e['EX'],'Def',e['Def'],'N',e['N'],'nfan',e['nfan'],'count_gap',e['count_gap'],flush=True)
