
import sys; sys.path.insert(0,'/workspace/p10-erdos827/research/p10')
from t import *
import random, time, itertools
TOL=1e-9
def pair_tables(X):
    n=len(X); P=list(itertools.combinations(range(n),2))
    ang=[]
    for i,j in P:
        idx=[k for k in range(n) if k!=i and k!=j]
        ang.append(np.sort(np.angle((X[idx]-X[i])*(X[idx]-X[j]))%np.pi))
    return P,np.array(ang)
def gain_add(X,P,ang,Z):
    """Delta M when adding each candidate z in Z (vectorised)"""
    Z=np.asarray(Z); n=len(X)
    I=np.array([p[0] for p in P]); J=np.array([p[1] for p in P])
    # (b) z joins classes of existing pairs
    a=np.angle((Z[:,None]-X[I][None,:])*(Z[:,None]-X[J][None,:]))%np.pi   # C x npairs
    g=np.zeros(len(Z))
    for k in range(len(P)):
        row=ang[k]
        lo=np.searchsorted(row,a[:,k]-TOL); hi=np.searchsorted(row,a[:,k]+TOL)
        cnt=hi-lo
        # wrap
        cnt+= (a[:,k]<TOL)*(row>np.pi-TOL).sum() + (a[:,k]>np.pi-TOL)*(row<TOL).sum()
        g+=cnt
    # (a) new apex pairs {z,y}
    for y in range(n):
        others=np.array([k for k in range(n) if k!=y])
        A=np.sort(np.angle((X[others][None,:]-Z[:,None])*(X[others][None,:]-X[y]))%np.pi,axis=1)
        eq=(np.diff(A,axis=1)<TOL)
        # count pairs in runs: number of equal pairs approx = sum over runs C(len,2); approximate by run-length
        # compute exactly via run lengths
        for c in np.nonzero(eq.any(1))[0]:
            row=A[c]; d=np.diff(np.r_[row,row[0]+np.pi])>TOL
            if not d.any(): g[c]+=len(row)*(len(row)-1)//2; continue
            k0=np.argmax(d); pos=np.nonzero(np.roll(d,-(k0+1)))[0]; runs=np.diff(np.r_[-1,pos])
            g[c]+=sum(int(r)*(int(r)-1)//2 for r in runs)
    return g
def loss_remove(X):
    M0=fastM(X); return np.array([M0-fastM(np.delete(X,i)) for i in range(len(X))]),M0
def candidates(X,rng,maxc=6000):
    n=len(X); C=[]
    for i,j in itertools.combinations(range(n),2):
        for k in range(n):
            if k!=i and k!=j: C.append(X[i]+X[j]-X[k])
    C=np.array(C)
    # dedupe & remove near existing
    C=C[np.min(np.abs(C[:,None]-X[None,:]),1)>1e-6]
    if len(C)>maxc: C=C[rng.choice(len(C),maxc,replace=False)]
    return gpfilter(X,C)
def gpfilter(X,C,th=1e-6):
    n=len(X); I,J=np.triu_indices(n,1)
    keep=np.ones(len(C),bool)
    for s in range(0,len(C),500):
        Z=C[s:s+500]
        a=X[I][None,:]; b=X[J][None,:]; z=Z[:,None]
        col=np.abs((np.conj(b-a)*(z-a)).imag)/(np.abs(b-a)*np.abs(z-a))
        k=col.min(1)>th
        T=np.array(list(itertools.combinations(range(n),3)))
        a,b,c=X[T[:,0]][None,:],X[T[:,1]][None,:],X[T[:,2]][None,:]
        cr=(a-c)*(b-z)/((a-z)*(b-c)); v=np.abs(cr.imag)/np.abs(cr)
        k&=v.min(1)>th
        keep[s:s+500]=k
    return C[keep]
def ok(X):
    col,cyc,_=gpvals(X)
    if col<1e-7 or cyc<1e-7: return False
    return mcf(X)[0]<=12
def run(X,iters,seed=0,log=""):
    rng=np.random.default_rng(seed); X=np.array(X,complex)
    best=fastM(X); t0=time.time()
    for it in range(iters):
        L,M0=loss_remove(X)
        order=np.argsort(L)
        improved=False
        for r in order[:4]:
            Y=np.delete(X,r); P,ang=pair_tables(Y)
            C=candidates(Y,rng); g=gain_add(Y,P,ang,C)
            for c in np.argsort(-g)[:25]:
                if g[c]<=L[r]: break
                Z=np.r_[Y,C[c]]
                if ok(Z):
                    m=fastM(Z)
                    if m>M0:
                        X=Z; improved=True; print(log,"it",it,"M",M0,"->",m,"(pred",M0-L[r]+g[c],")",round(time.time()-t0),"s"); sys.stdout.flush(); break
            if improved: break
        if not improved: print(log,"stuck at",M0); break
    return X
if __name__=="__main__":
    import pickle
    which=sys.argv[1]
    if which=="cs":
        import cmath; random.seed(1)
        Pt=complex(0.3,0.7); d1=cmath.exp(1j*0.4); d2=cmath.exp(1j*1.9)
        U=[Pt]+[Pt+d1*random.uniform(0.5,6)*(random.choice([-1,1])) for _ in range(11)]+[Pt+d2*random.uniform(0.5,6)*random.choice([-1,1]) for _ in range(6)]
        X=[]
        for u in U: w=cmath.sqrt(u); X+=[w,-w]
        X.append(cmath.sqrt(Pt+d2*2.345)); X=np.array(X)
    elif which=="cube":
        rng=np.random.default_rng(0); v=rng.normal(size=5)+1j*rng.normal(size=5)
        X=np.array([sum(e*vi for e,vi in zip(eps,v)) for eps in itertools.product([0,1],repeat=5)]+list(rng.normal(size=5)+1j*rng.normal(size=5)))
    elif which=="mid":
        from mid import build; X=build(0,False)
    X=run(X,int(sys.argv[2]),log=which)
    np.save("best_%s.npy"%which,X); print("final",which,fastM(X))
