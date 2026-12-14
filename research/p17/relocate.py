
import numpy as np, sys, time, itertools
from lib import *
def gp_local(Y,k,thr):
    """GP margins of X={0}U1/conj(Y) involving point k (index in Y). returns min(col,cc)"""
    X=np.concatenate([[0],1/np.conj(Y)]); z=X[k+1]
    others=np.array([i for i in range(len(X)) if i!=k+1])
    Xo=X[others]
    pr=np.array(list(itertools.combinations(range(len(Xo)),2)))
    b=Xo[pr[:,0]];c=Xo[pr[:,1]]
    col=np.abs(((b-z).conjugate()*(c-z)).imag)/(np.abs(b-z)*np.abs(c-z))
    tr=np.array(list(itertools.combinations(range(len(Xo)),3)))
    a=z;b=Xo[tr[:,0]];c=Xo[tr[:,1]];d=Xo[tr[:,2]]
    cr=(a-c)*(b-d)/((a-d)*(b-c)); cc=np.abs(cr.imag)/np.abs(cr)
    cr2=(a-b)*(c-d)/((a-d)*(c-b)); cc2=np.abs(cr2.imag)/np.abs(cr2)
    return min(col.min(),np.minimum(cc,cc2).min())
def mirror_lines(Y):
    """lines M(y,q): through y, direction u with u^2 = conj-reflection of (q-y) about direction (0-y): reflect d=q-y across line through y with direction w=-y:  d' = w^2/|w|^2 * conj(d) """
    n=len(Y); I,J=np.where(~np.eye(n,dtype=bool))
    y=Y[I]; d=Y[J]-y; w=-y
    dr=(w*w/np.abs(w)**2)*np.conj(d)
    dr/=np.abs(dr)
    return I,J,y,dr
def candidates(Y,tol=1e-9,top=30,rng=None):
    I,J,p,d=mirror_lines(Y)
    m=len(p)
    # sample pairs of lines (all pairs ~ m^2/2)
    ii,jj=np.triu_indices(m,1)
    keep=I[ii]!=I[jj]
    ii=ii[keep];jj=jj[keep]
    # intersect p1+t d1 = p2+s d2
    cr=(d[ii].conjugate()*d[jj]).imag
    ok=np.abs(cr)>1e-6
    ii=ii[ok];jj=jj[ok];cr=cr[ok]
    t=((p[jj]-p[ii]).conjugate()*d[jj]).imag/cr
    # careful: solve p1+t d1 = p2+s d2 -> t = Im(conj(d2)(p2-p1))/Im(conj(d2)d1)
    t=((d[jj].conjugate()*(p[jj]-p[ii])).imag)/((d[jj].conjugate()*d[ii]).imag)
    pt=p[ii]+t*d[ii]
    good=np.isfinite(pt)&(np.abs(pt)<30)&(np.abs(pt)>0.02)
    pt=pt[good]
    # exclude near existing points
    key=np.round(pt.real/1e-6).astype(np.int64)*1000003+np.round(pt.imag/1e-6).astype(np.int64)
    u,inv,cnt=np.unique(key,return_inverse=True,return_counts=True)
    order=np.argsort(-cnt)[:top*4]
    out=[]
    for o in order:
        idx=np.where(inv==o)[0][0]
        z=pt[idx]
        if np.min(np.abs(Y-z))<1e-4: continue
        out.append((cnt[o],z))
        if len(out)>=top: break
    return out
def search(Y,k,tmax,thr,seed=0,verbose=False,target='L'):
    rng=np.random.default_rng(seed)
    cur=value(Y,1e-9,ret=True)
    t0=time.time(); it=0; bestv=cur; bestY=Y.copy()
    while time.time()-t0<tmax:
        it+=1
        r=rng.integers(len(Y))
        Yr=np.delete(Y,r)
        cands=candidates(Yr,top=12)
        best=None
        for cnt,z in cands:
            Z=np.insert(Yr,r,z)
            # exactness: refine nothing; evaluate
            v=value(Z,1e-8,ret=True)
            if best is None or v[0]>best[0][0]: 
                if gp_local(Z,r,thr)>thr: best=(v,Z)
        if best is not None and best[0][0]>=cur[0]-rng.choice([0,0,0,20,60]):
            Y=best[1];cur=best[0]
            if cur[0]>bestv[0]: bestv=cur;bestY=Y.copy()
        if verbose and it%20==0: print(it,cur[:3],'best',bestv[:3],flush=True)
    return bestY,bestv
if __name__=="__main__":
    f=sys.argv[1]; a=int(sys.argv[2]); tm=float(sys.argv[3]); thr=float(sys.argv[4]); seed=int(sys.argv[5])
    import os
    if not os.path.exists(f):
        X=np.load('/workspace/p16-erdos827/research/p10/'+f); Y=1/np.conj(np.delete(X,a)-X[a])
    else: Y=np.load(f)
    print('start',value(Y,1e-9,ret=True)[:3],flush=True)
    Yb,vb=search(Y,0,tm,thr,seed,verbose=True)
    print('final best',vb[:3],flush=True)
    np.save('reloc_%s_%d.npy'%(f[:-4],seed),Yb)
