import numpy as np, itertools, sys
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
def tangential(rho,k,rng):
    th=np.sort(rng.uniform(0,2*np.pi,k))
    # ensure gaps < pi
    while np.max(np.diff(np.r_[th,th[0]+2*np.pi]))>=np.pi*0.9:
        th=np.sort(rng.uniform(0,2*np.pi,k))
    pts=[]
    for i in range(k):
        t1,t2=th[i],th[(i+1)%k]
        A=np.array([[np.cos(t1),np.sin(t1)],[np.cos(t2),np.sin(t2)]])
        pts.append(np.linalg.solve(A,[rho,rho]))
    return np.array(pts)
def circR(p,q,r):
    a=np.linalg.norm(q-r);b=np.linalg.norm(p-r);c=np.linalg.norm(p-q)
    cr=abs((q-p)[0]*(r-p)[1]-(q-p)[1]*(r-p)[0])
    return a*b*c/(2*cr)
def build(k1,k2,rho1,rho2,rng):
    Q=np.vstack([tangential(rho1,k1,rng),tangential(rho2,k2,rng)])
    P=Q/np.sum(Q**2,axis=1)[:,None]
    return np.vstack([[0,0],P])
def analyse(X):
    n=len(X); tri=list(itertools.combinations(range(n),3))
    R={t:circR(*X[list(t)]) for t in tri}
    vals=np.array(list(R.values()))
    # classes by tolerance
    keys={}
    for t,v in R.items(): keys.setdefault(round(v,7),[]).append(t)
    cls={t:round(R[t],7) for t in tri}
    big=sorted(((len(v),k) for k,v in keys.items()),reverse=True)[:6]
    # per-vertex class sizes
    from collections import Counter
    dense=0; S=0
    for a in range(n):
        c=Counter(cls[t] for t in tri if a in t)
        for m in c.values():
            if m>=13: dense+=1; S+=m*(m-12)
    # E(B)
    E=0
    for B in itertools.combinations(range(n),2):
        c=Counter(cls[tuple(sorted(B+(x,)))] for x in range(n) if x not in B)
        E+=sum(m*(m-1) for m in c.values())
    Def=34*len(list(itertools.combinations(range(n),2)))-E
    # rainbow 5-sets
    good=0;tot=0;goodA=0;totA=0
    for F in itertools.combinations(range(n),5):
        ks=[cls[t] for t in itertools.combinations(F,3)]
        ok=len(set(ks))==10
        tot+=1;good+=ok
        if 0 in F: totA+=1;goodA+=ok
    return dict(top=big,dense=dense,S=S,needS=23310+21*Def,E=E,good=good,tot=tot,goodA=goodA,totA=totA)
X=build(18,18,1.0,1.7,rng)
print(analyse(X))
