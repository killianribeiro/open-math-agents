
import numpy as np, itertools, math
from collections import defaultdict
TRI = list(itertools.combinations(range(37),3))
def radii(P):
    T=np.array(TRI); a=P[T[:,0]];b=P[T[:,1]];c=P[T[:,2]]
    A=np.linalg.norm(b-c,axis=1);B=np.linalg.norm(a-c,axis=1);C=np.linalg.norm(a-b,axis=1)
    ar=np.abs((b-a)[:,0]*(c-a)[:,1]-(b-a)[:,1]*(c-a)[:,0])/2
    return A*B*C/(4*ar)
def classes(vals, idx, tol):
    # group indices idx by value within relative tol
    o=sorted(idx,key=lambda i:vals[i]); out=[]; cur=[o[0]]
    for i in o[1:]:
        if abs(vals[i]-vals[cur[-1]])<=tol*max(1,abs(vals[i])): cur.append(i)
        else: out.append(cur); cur=[i]
    out.append(cur); return out
def gp(P):
    n=len(P); T=np.array(TRI)
    a=P[T[:,0]];b=P[T[:,1]];c=P[T[:,2]]
    col=np.abs((b-a)[:,0]*(c-a)[:,1]-(b-a)[:,1]*(c-a)[:,0]).min()
    L=np.c_[P[:,0]**2+P[:,1]**2,P,np.ones(n)]
    Q=np.array(list(itertools.combinations(range(n),4)))
    cyc=np.abs(np.linalg.det(L[Q])).min()
    return col,cyc
def evaluate(P, tol=1e-9, full=True):
    P=np.asarray(P,float); n=len(P); assert n==37
    R=radii(P)
    tri_id={t:i for i,t in enumerate(TRI)}
    # per vertex classes
    EX=0; N=0; fans=[]; maxc=0
    for a in range(n):
        idx=[i for i,t in enumerate(TRI) if a in t]
        cl=classes(R,idx,tol)
        sz=sorted([len(c) for c in cl],reverse=True)
        EX+=sum(c*max(0,c-12) for c in sz); N+=sum(c*(c-1) for c in sz)
        maxc=max(maxc,sz[0])
        if len(sz)>1 and sz[1]>=13: fans.append((a,sz[0],sz[1]))
    Def=0; P2=0
    for B in itertools.combinations(range(n),2):
        idx=[tri_id[tuple(sorted(B+(x,)))] for x in range(n) if x not in B]
        cl=classes(R,idx,tol)
        op=sum(len(c)*(len(c)-1) for c in cl); P2+=op
        Def+=max(0,34-op)
    # hull
    from math import atan2
    hull=hullcount(P)
    D4=0
    if full:
        for Q in itertools.combinations(range(n),4):
            rs=sorted(R[tri_id[t]] for t in itertools.combinations(Q,3))
            if any(abs(rs[i+1]-rs[i])<=tol*max(1,rs[i]) for i in range(3)): D4+=1
    return dict(EX=EX,Def=Def,N=N,D4=D4,hull=hull,maxclass=maxc,fans=fans[:5],nfan=len(fans),
        count_ok=23310+21*Def<=EX, count_gap=EX-(23310+21*Def),
        hull_ok=38*hull<=222+Def, energy_ok=778554<=46*D4+N, energy_gap=46*D4+N-778554,
        fan_ok=N+18*Def<=803862, fan_gap=803862-N-18*Def, two_ok=len(fans)>0)
def hullcount(P):
    pts=sorted(map(tuple,P))
    def cross(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    lo=[];up=[]
    for p in pts:
        while len(lo)>=2 and cross(lo[-2],lo[-1],p)<=0: lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(up)>=2 and cross(up[-2],up[-1],p)<=0: up.pop()
        up.append(p)
    return len(lo)+len(up)-2
