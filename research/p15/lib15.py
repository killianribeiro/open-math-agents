import os
os.environ.setdefault('OMP_NUM_THREADS','1');os.environ.setdefault('OPENBLAS_NUM_THREADS','1')

import numpy as np, itertools, math, sys, time
from scipy.optimize import least_squares
sys.path.insert(0,'/workspace/p5/scratch')
from p5_eval import evaluate, gp
N=37
def logR_vec(P,T):
    a=P[T[:,0]];b=P[T[:,1]];c=P[T[:,2]]
    A=((b-c)**2).sum(1);B=((a-c)**2).sum(1);C=((a-b)**2).sum(1)
    cr=(b-a)[:,0]*(c-a)[:,1]-(b-a)[:,1]*(c-a)[:,0]
    return 0.5*(np.log(A)+np.log(B)+np.log(C))-np.log(2*np.abs(cr)+1e-300)
def normgp(P):
    P=P-P.mean(0); P=P/np.abs(P).max()
    col,cyc=gp(P)
    d=np.linalg.norm(P[:,None]-P[None],axis=2)+np.eye(N)*9
    return P,col,cyc,d.min()

def hyper(k,deg,rng,maxmult=2,outside=True,tries=50):
    from collections import Counter
    best=None
    for attempt in range(tries):
        degv=np.zeros(N,int); pm=Counter(); tris=set()
        def ok(t):
            return t not in tris and all(pm[p]<maxmult for p in itertools.combinations(t,2))
        def add(t):
            tris.add(t)
            for z in t: degv[z]+=1
            for p in itertools.combinations(t,2): pm[p]+=1
        # phase 1 inside D
        stall=0
        while stall<300:
            need=[v for v in range(k) if degv[v]<deg]
            if len(need)<3: break
            t=tuple(sorted(rng.choice(need,3,replace=False)))
            if ok(t): add(t); stall=0
            else: stall+=1
        # phase 2: with outside vertices (or saturated D vertices)
        out=list(range(k,N)); guard=0
        while degv[:k].min()<deg and guard<20000:
            guard+=1
            need=[v for v in range(k) if degv[v]<deg]
            v=need[rng.integers(len(need))]
            if len(need)>=2 and rng.random()<0.7:
                w=need[rng.integers(len(need))]
                x=out[rng.integers(len(out))] if outside else rng.integers(k)
                t=tuple(sorted((v,w,x)))
            else:
                pool=out if outside else list(range(k))
                w,x=rng.choice(pool,2,replace=False); t=tuple(sorted((v,w,x)))
            if len(set(t))==3 and ok(t): add(t)
        if degv[:k].min()>=deg and (best is None or len(tris)<len(best)): best=sorted(tris)
    return [tuple(int(z) for z in t) for t in best] if best else None

def jac_logR(P,T):
    a=P[T[:,0]];b=P[T[:,1]];c=P[T[:,2]]
    A=((b-c)**2).sum(1)[:,None];B=((a-c)**2).sum(1)[:,None];C=((a-b)**2).sum(1)[:,None]
    u=b-a; v=c-a; cr=(u[:,0]*v[:,1]-u[:,1]*v[:,0])[:,None]
    dcb=np.c_[v[:,1],-v[:,0]]; dcc=np.c_[-u[:,1],u[:,0]]; dca=-(dcb+dcc)
    ga=(a-c)/B+(a-b)/C - dca/cr
    gb=(b-c)/A+(b-a)/C - dcb/cr
    gc=(c-b)/A+(c-a)/B - dcc/cr
    return ga,gb,gc
def solve(T,grp,ngroups,rng,starts=10,P0=None,noise=1.0,maxnfev=2000,tol=1e-12):
    T=np.asarray(T,int);grp=np.asarray(grp,int); m=len(T); nv=74+ngroups-1
    rows=np.arange(m)
    def F(x):
        P=x[:74].reshape(N,2); lr=np.r_[0.0,x[74:]]
        return np.r_[logR_vec(P,T)-lr[grp],1e-6*x[:74]]
    def J(x):
        P=x[:74].reshape(N,2)
        Jm=np.zeros((m+74,nv))
        g=jac_logR(P,T)
        for k in range(3):
            for d in range(2):
                np.add.at(Jm,(rows,2*T[:,k]+d),g[k][:,d])
        for gi in range(1,ngroups):
            Jm[rows[grp==gi],74+gi-1]=-1
        Jm[m+np.arange(74),np.arange(74)]=1e-6
        return Jm
    best=None
    for s in range(starts):
        P=(rng.normal(size=(N,2)) if P0 is None else P0+noise*rng.normal(size=P0.shape))
        x0=np.r_[P.ravel(),np.zeros(ngroups-1)]
        try:
            sol=least_squares(F,x0,jac=J,method='lm',xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=maxnfev)
        except Exception as e:
            continue
        res=np.abs(F(sol.x)[:m]).max()
        if not np.isfinite(res): continue
        P=sol.x[:74].reshape(N,2)
        if best is None or res<best[0]: best=(res,P.copy(),sol.x[74:].copy())
        if res<tol: break
    return best

PAIRS=np.array(list(itertools.combinations(range(N),2)))
TRIS=np.array(list(itertools.combinations(range(N),3)))

def barrier(P,smin=1e-2,w=1.0,jac=False,**kw):
    T=TRIS; a=P[T[:,0]];b=P[T[:,1]];c=P[T[:,2]]
    A=((b-c)**2).sum(1);B=((a-c)**2).sum(1);C=((a-b)**2).sum(1)
    u=b-a;v=c-a; cr=u[:,0]*v[:,1]-u[:,1]*v[:,0]
    h=np.log(np.abs(cr)+1e-300)-(np.log(A)+np.log(B)+np.log(C))/3-np.log(smin)
    act=h<0
    if not jac: return np.where(act,-w*h,0.0)
    crc=cr[:,None]
    dcb=np.c_[v[:,1],-v[:,0]]; dcc=np.c_[-u[:,1],u[:,0]]; dca=-(dcb+dcc)
    ga=dca/crc-(2*(a-c)/B[:,None]+2*(a-b)/C[:,None])/3
    gb=dcb/crc-(2*(b-c)/A[:,None]+2*(b-a)/C[:,None])/3
    gc=dcc/crc-(2*(c-b)/A[:,None]+2*(c-a)/B[:,None])/3
    Jt=np.zeros((len(T),74)); r=np.arange(len(T)); s=(-w*act)[:,None]
    for k,gk in ((0,ga),(1,gb),(2,gc)):
        for d in range(2): Jt[r,2*T[:,k]+d]+=(s*gk)[:,d]
    return Jt
def solveB(T,grp,ngroups,rng,starts=10,P0=None,noise=1.0,maxnfev=400,tol=1e-12,smin=1e-2,verbose=False,extraF=None):
    T=np.asarray(T,int);grp=np.asarray(grp,int); m=len(T); nv=74+ngroups-1
    rows=np.arange(m)
    def F(x):
        P=x[:74].reshape(N,2); lr=np.r_[0.0,x[74:]]
        return np.r_[logR_vec(P,T)-lr[grp],barrier(P,smin),1e-6*x[:74]]
    def J(x):
        P=x[:74].reshape(N,2)
        Jm=np.zeros((m,nv)); g=jac_logR(P,T)
        for k in range(3):
            for d in range(2): np.add.at(Jm,(rows,2*T[:,k]+d),g[k][:,d])
        for gi in range(1,ngroups): Jm[rows[grp==gi],74+gi-1]=-1
        Jb=barrier(P,smin,jac=True); Jb=np.c_[Jb,np.zeros((len(Jb),ngroups-1))]
        Ja=np.zeros((74,nv)); Ja[np.arange(74),np.arange(74)]=1e-6
        return np.vstack([Jm,Jb,Ja])
    best=None
    for s in range(starts):
        P=(rng.normal(size=(N,2))*1.5 if P0 is None else P0+noise*rng.normal(size=P0.shape))
        x0=np.r_[P.ravel(),np.zeros(ngroups-1)]
        try:
            sol=least_squares(F,x0,jac=J,method='lm',xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=maxnfev)
        except Exception as e:
            if verbose: print('err',e); 
            continue
        f=F(sol.x); res=np.abs(f[:m]).max(); bres=np.abs(f[m:-74]).max()
        tot=max(res,bres)
        if verbose: print(' start',s,'res %.1e bar %.1e'%(res,bres),flush=True)
        if not np.isfinite(tot): continue
        P=sol.x[:74].reshape(N,2)
        if best is None or tot<best[0]: best=(tot,P.copy(),sol.x[74:].copy(),res,bres)
        if tot<tol: break
    return best

def Jfull(P,T,grp,ngroups):
    m=len(T); rows=np.arange(m); Jm=np.zeros((m,74+ngroups)); g=jac_logR(P,T)
    for k in range(3):
        for d in range(2): np.add.at(Jm,(rows,2*T[:,k]+d),g[k][:,d])
    Jm[rows,74+grp]=-1
    return Jm
def newton_mn(T,grp,ngroups,rng,starts=10,iters=60,P0=None,noise=1.0,tol=1e-13):
    T=np.asarray(T,int);grp=np.asarray(grp,int)
    best=None
    for s in range(starts):
        P=(rng.normal(size=(N,2)) if P0 is None else P0+noise*rng.normal(size=P0.shape))
        lr=np.zeros(ngroups)
        for g in range(ngroups):
            sel=grp==g
            if sel.any(): lr[g]=np.median(logR_vec(P,T[sel]))
        x=np.r_[P.ravel(),lr]
        f=logR_vec(P,T)-lr[grp]; nf=np.abs(f).max()
        for it in range(iters):
            J=Jfull(x[:74].reshape(N,2),T,grp,ngroups)
            dx=-np.linalg.lstsq(J,f,rcond=1e-10)[0]
            step=1.0
            while step>1e-4:
                xn=x+step*dx; Pn=xn[:74].reshape(N,2)
                fn=logR_vec(Pn,T)-xn[74:][grp]
                if np.all(np.isfinite(fn)) and np.abs(fn).max()<nf*(1-0.1*step) : break
                step/=2
            else: break
            x=xn; f=fn; nf=np.abs(f).max()
            if nf<tol: break
        P=x[:74].reshape(N,2)
        Pn_,col,cyc,dm=normgp(P)
        rec=(nf,Pn_,x[74:].copy(),col,cyc,dm)
        good = nf<1e-11 and col>1e-7 and cyc>1e-10
        key=(0 if good else 1, nf)
        if best is None or key<best[0]: best=(key,rec)
        if good: break
    return best[1]

def hyperopt(d,lam,rng,deg=13,tries=200):
    from collections import Counter
    for _ in range(tries):
        pm=Counter(); degv=np.zeros(N,int); tris=[]; out=list(range(d,N))
        def okp(t): return all(pm[p]<lam for p in itertools.combinations(t,2))
        def add(t):
            tris.append(t)
            for z in t: degv[z]+=1
            for p in itertools.combinations(t,2): pm[p]+=1
        pairs=[p for p in itertools.combinations(range(d),2)]*lam
        rng.shuffle(pairs); fail=False
        for a,b in pairs:
            if degv[a]>=deg or degv[b]>=deg: continue
            xs=[x for x in out if okp(tuple(sorted((a,b,x))))]
            if not xs: continue
            xs.sort(key=lambda x:degv[x]+rng.random()); add(tuple(sorted((a,b,xs[0]))))
        for a in range(d):
            g=0
            while degv[a]<deg and g<5000:
                g+=1; x,y=rng.choice(out,2,replace=False); t=tuple(sorted((a,x,y)))
                if okp(t): add(t)
            if degv[a]<deg: fail=True;break
        if not fail: return [tuple(int(z) for z in t) for t in tris]
    return None

def mirror_res(P,Q):
    z=P[:,0]+1j*P[:,1]
    a,b,x,y=z[Q[:,0]],z[Q[:,1]],z[Q[:,2]],z[Q[:,3]]
    w=(a-x)*(a-y)*np.conj((b-x)*(b-y))
    return np.imag(w)/np.abs(w)
def newton_gen(F,x0,iters=80,tol=1e-13,h=1e-7):
    x=x0.copy(); f=F(x); nf=np.abs(f).max()
    for it in range(iters):
        J=np.empty((len(f),len(x)))
        for i in range(len(x)):
            xp=x.copy(); xp[i]+=h; J[:,i]=(F(xp)-f)/h
        dx=-np.linalg.lstsq(J,f,rcond=1e-10)[0]; step=1.0
        while step>1e-4:
            xn=x+step*dx; fn=F(xn)
            if np.all(np.isfinite(fn)) and np.abs(fn).max()<nf*(1-0.1*step): break
            step/=2
        else: break
        x=xn;f=fn;nf=np.abs(f).max()
        if nf<tol: break
    return x,nf
def solve_mirror(tris,rng,starts=8):
    """tris single radius; for pairs appearing twice, second triangle uses mirror equation"""
    from collections import defaultdict
    seen=defaultdict(list)
    for i,t in enumerate(tris):
        for p in itertools.combinations(t,2): seen[p].append(i)
    rad=[];Q=[]; used=set()
    replaced=set()
    for p,lst in seen.items():
        if len(lst)==2 and lst[1] not in replaced and lst[0] not in replaced:
            i,j=lst; x=[z for z in tris[i] if z not in p][0]; y=[z for z in tris[j] if z not in p][0]
            Q.append((p[0],p[1],x,y)); replaced.add(j)
    # each replaced triangle: radius equality implied by mirror+other triangle's radius
    T=np.array(tris); keep=np.array([i not in replaced for i in range(len(tris))]); Q=np.array(Q,int).reshape(-1,4)
    best=None
    for s in range(starts):
        P=rng.normal(size=(N,2)); x0=np.r_[P.ravel(),np.median(logR_vec(P,T))]
        def F(x):
            P=x[:74].reshape(N,2)
            return np.r_[logR_vec(P,T[keep])-x[74], mirror_res(P,Q) if len(Q) else []]
        x,nf=newton_gen(F,x0)
        P=x[:74].reshape(N,2); allres=np.abs(logR_vec(P,T)-x[74]).max()
        Pn,col,cyc,dm=normgp(P)
        good=nf<1e-11 and allres<1e-10 and cyc>1e-10 and col>1e-7
        rec=(max(nf,allres),Pn,col,cyc,dm)
        if best is None or (good, -rec[0]) > (best[0], -best[1][0]): best=(good,rec)
        if good: break
    return best[1], len(Q)
