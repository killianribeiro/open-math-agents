
import numpy as np, sys, time, random
sys.path.insert(0,'.')
from lib import *
n=36
def gp_margin(Y):
    """min normalised general-position margin of X = {0} U 1/conj(Y).  returns (collinear_min, concyclic_min)"""
    X=np.concatenate([[0],1/np.conj(Y)])
    N=len(X)
    import itertools
    T=np.array(list(itertools.combinations(range(N),3)))
    a=X[T[:,0]];b=X[T[:,1]];c=X[T[:,2]]
    col=np.abs(((b-a).conjugate()*(c-a)).imag)/(np.abs(b-a)*np.abs(c-a))
    Q=np.array(list(itertools.combinations(range(N),4)))
    a=X[Q[:,0]];b=X[Q[:,1]];c=X[Q[:,2]];d=X[Q[:,3]]
    cr=(a-c)*(b-d)/((a-d)*(b-c))
    cc=np.abs(cr.imag)/np.abs(cr)
    # use min over the 3 cross-ratio forms handled by symmetry of |Im|/|cr|? use also other pairing
    cr2=(a-b)*(c-d)/((a-d)*(c-b)); cc2=np.abs(cr2.imag)/np.abs(cr2)
    return col.min(), np.minimum(cc,cc2).min()
def eqs_res_jac(Y,classesE,I,J,Pidx):
    Jm=jac_rho(Y,I,J)
    rho=rho_pairs(Y)[2]
    res=[];rows=[]
    for c in classesE:
        e0=c[0]
        for e in c[1:]:
            res.append((rho[e]-rho[e0])/rho[e0]); rows.append((Jm[e]-Jm[e0])/rho[e0])
    return np.array(res),np.array(rows)
def polish(Y,classesE,I,J,iters=30,tol=1e-13):
    Y=Y.copy()
    for it in range(iters):
        res,A=eqs_res_jac(Y,classesE,I,J,None)
        if len(res)==0: return Y,0.0
        r=np.abs(res).max()
        if r<tol: return Y,r
        d=np.linalg.lstsq(A,-res,rcond=1e-10)[0]
        # damping
        t=1.0
        while t>1e-3:
            Z=Y+t*(d[0::2]+1j*d[1::2])
            res2,_=eqs_res_jac(Z,classesE,I,J,None)
            if np.abs(res2).max()<r*(1-0.3*t) or np.abs(res2).max()<tol: break
            t/=2
        Y=Z
        if np.abs(Y).max()>1e3 or np.abs(Y).min()<1e-3: return Y,1.0
    res,_=eqs_res_jac(Y,classesE,I,J,None)
    return Y,np.abs(res).max()
def class_stats(c,I,J):
    deg={}
    for e in c:
        deg[I[e]]=deg.get(I[e],0)+1;deg[J[e]]=deg.get(J[e],0)+1
    return len(c),sum(1 for v in deg.values() if v>=2),max(deg.values())
def Lval(classesE,I,J):
    EX=0;d2=0
    for c in classesE:
        k,dd,_=class_stats(c,I,J); d2+=dd
        if k>12: EX+=k*(k-12)
    return EX+21*d2,EX,d2
def build(seed,tmax=300,gpthr=2e-7,verbose=False,Y0=None,maxtry=40,C0=None):
    rnd=random.Random(seed); rng=np.random.default_rng(seed)
    Y=Y0 if Y0 is not None else (rng.uniform(0.7,1.4,n)*np.exp(2j*np.pi*rng.uniform(0,1,n)))
    I,J,_=rho_pairs(Y)
    classesE=[list(map(int,c)) for c in C0] if C0 is not None else []
    t0=time.time(); fails=set()
    while time.time()-t0<tmax:
        rho=rho_pairs(Y)[2]
        inC={}
        for ci,c in enumerate(classesE):
            for e in c: inC[e]=ci
        # build all current classes incl singletons, sorted by rho
        o=np.argsort(rho); groups=[]; seen=set()
        for e in o:
            e=int(e)
            if e in inC:
                if inC[e] in seen: continue
                seen.add(inC[e]); groups.append(('c',inC[e]))
            else: groups.append(('s',e))
        def mem(g): return classesE[g[1]] if g[0]=='c' else [g[1]]
        base,_,_=Lval(classesE,I,J)
        cands=[]
        for gi in range(len(groups)):
            for gj in range(gi+1,min(gi+4,len(groups))):
                A=mem(groups[gi]);B=mem(groups[gj])
                key=(min(A),min(B),len(A),len(B))
                if key in fails: continue
                M=A+B
                k,dd,mx=class_stats(M,I,J)
                if mx>2: continue
                new=Lval([M],I,J)[0]-Lval([A],I,J)[0]-Lval([B],I,J)[0]
                gap=abs(rho[A[0]]-rho[B[0]])/rho[A[0]]
                cands.append((new/(gap+0.01)+rnd.random()*0.1,new,gap,groups[gi],groups[gj],key))
        if not cands: break
        cands.sort(key=lambda t:-t[0])
        ok=False
        for sc,new,gap,ga,gb,key in cands[:maxtry]:
            A=mem(ga);B=mem(gb)
            newE=[c for ci,c in enumerate(classesE) if not ((ga[0]=='c' and ga[1]==ci) or (gb[0]=='c' and gb[1]==ci))]+[A+B]
            Z,r=polish(Y,newE,I,J)
            if r<1e-12:
                gm=gp_margin(Z)
                if min(gm)>gpthr:
                    Y=Z;classesE=newE;ok=True;break
            fails.add(key)
        if not ok: break
        if verbose:
            print(len(classesE),Lval(classesE,I,J),flush=True)
    return Y,classesE
if __name__=="__main__":
    seed=int(sys.argv[1]); tm=float(sys.argv[2])
    Y,cE=build(seed,tm,verbose=False)
    I,J,_=rho_pairs(Y)
    L=value(Y,1e-9,ret=True)
    print('seed',seed,'L',L[0],'EX',L[1],'D',L[2],'gp',gp_margin(Y),'ncls',len(cE))
    np.save('b_%d.npy'%seed,Y)

def start_classes(Y,tol=1e-9):
    I,J,rho=rho_pairs(Y)
    return [c for c in classes(rho,tol) if len(c)>=2]
