
import numpy as np, itertools, math, sys
sys.path.insert(0,'/workspace/p10-erdos827/research/p6')
from mtools import M_of as bruteM_R   # brute force from circumradii
def toC(P):
    P=np.asarray(P)
    return P if np.iscomplexobj(P) else P[:,0]+1j*P[:,1]
def toR(P):
    P=toC(P); return np.c_[P.real,P.imag]
PAIRS=None
def fastM(P,tol=1e-9,detail=False):
    """complex criterion: for pair {x,y}, b~c iff arg((b-x)(b-y)) equal mod pi"""
    P=toC(P); n=len(P); M=0; det=[]
    for i,j in itertools.combinations(range(n),2):
        idx=np.array([k for k in range(n) if k!=i and k!=j])
        ang=np.sort(np.angle((P[idx]-P[i])*(P[idx]-P[j]))%np.pi)
        d=np.diff(np.r_[ang,ang[0]+np.pi])
        brk=d>tol
        if not brk.any(): g=[len(ang)]
        else:
            k0=np.argmax(brk); rolled=np.roll(brk,-(k0+1))
            pos=np.nonzero(rolled)[0]; g=np.diff(np.r_[-1,pos])
        c=sum(int(x)*(int(x)-1)//2 for x in g); M+=c
        if detail and c: det.append(((i,j),[int(x) for x in g if x>1]))
    return (M,det) if detail else M
def bruteM(P,tol=1e-8): return bruteM_R(toR(P),tol)
def gpvals(P):
    """min normalised |cross| over triples and min normalised |Im cross-ratio| over 4-sets"""
    P=toC(P); n=len(P)
    T=np.array(list(itertools.combinations(range(n),3)))
    a,b,c=P[T[:,0]],P[T[:,1]],P[T[:,2]]
    col=(np.abs((np.conj(b-a)*(c-a)).imag)/(np.abs(b-a)*np.abs(c-a))).min()
    Q=np.array(list(itertools.combinations(range(n),4)))
    a,b,c,d=(P[Q[:,k]] for k in range(4))
    cr=(a-c)*(b-d)/((a-d)*(b-c))
    v=np.abs(cr.imag)/np.abs(cr); k=np.argmin(v)
    return col,v.min(),tuple(Q[k])
def mcf(P,tol=1e-8):
    """max centre-free subset size over rectangular conics through 4-sets; also returns conic list"""
    X=toR(P); n=len(X)
    V=np.c_[X[:,0]**2-X[:,1]**2, 2*X[:,0]*X[:,1], X[:,0], X[:,1], np.ones(n)]
    Vn=V/np.linalg.norm(V,axis=1,keepdims=True)
    Q=np.array(list(itertools.combinations(range(n),4)))
    A=Vn[Q]; u,s,vt=np.linalg.svd(A)
    ok=s[:,-1]>1e-9*s[:,0]
    best=0; seen={}; 
    for k in np.nonzero(ok)[0]:
        c=vt[k,-1]; vals=np.abs(Vn@c)
        on=tuple(np.nonzero(vals<tol)[0])
        if on in seen: continue
        Aa,Bb,D,E,F=c
        if abs(Aa)+abs(Bb)<1e-12: seen[on]=(0,0); continue
        cen=np.array([-(Aa*D+Bb*E),Aa*E-Bb*D])/(2*(Aa*Aa+Bb*Bb))
        Pp=X[list(on)]; used=set(); pairs=0
        for s1,s2 in itertools.combinations(range(len(on)),2):
            if s1 in used or s2 in used: continue
            if np.linalg.norm(Pp[s1]+Pp[s2]-2*cen)<1e-7*max(1,np.abs(Pp).max()): pairs+=1; used|={s1,s2}
        seen[on]=(pairs,len(on)-pairs)
        best=max(best,len(on)-pairs)
    contrib=sorted([(p*math.comb(len(on)-2,2),len(on),p) for on,(p,q) in seen.items() if p>0],reverse=True)
    return best,contrib
def report(name,P,brute=True):
    m=fastM(P); g=gpvals(P); b,con=mcf(P)
    s="%s n=%d fastM=%d"%(name,len(P),m)
    if brute: s+=" bruteM=%d"%bruteM(P)
    s+=" gp(col=%.2e,cyc=%.2e) mcf=%d topconics=%s sumconics=%d"%(g[0],g[1],b,con[:6],sum(c[0] for c in con))
    print(s); sys.stdout.flush()
    return m
