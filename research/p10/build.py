import warnings; warnings.filterwarnings('ignore')

import sys; sys.path.insert(0,'/workspace/p10-erdos827/research/p10')
from greedy import *
def circ(a,b,c):
    d=2*(a.real*(b.imag-c.imag)+b.real*(c.imag-a.imag)+c.real*(a.imag-b.imag))
    ux=(abs(a)**2*(b.imag-c.imag)+abs(b)**2*(c.imag-a.imag)+abs(c)**2*(a.imag-b.imag))/d
    uy=(abs(a)**2*(c.real-b.real)+abs(b)**2*(a.real-c.real)+abs(c)**2*(b.real-a.real))/d
    o=complex(ux,uy); return o,abs(o-a)
def mirror_circles(X,rng,k):
    n=len(X); out=[]
    for _ in range(k):
        b,c,x=rng.choice(n,3,replace=False); o,r=circ(X[b],X[c],X[x])
        u=(X[c]-X[b])/abs(X[c]-X[b]); o2=X[b]+u*np.conj((o-X[b])/u); out.append((o2,r))
    return out
def inter(c1,c2):
    (o1,r1),(o2,r2)=c1,c2; d=abs(o2-o1)
    if d<1e-12 or d>r1+r2 or d<abs(r1-r2): return []
    a=(r1*r1-r2*r2+d*d)/(2*d); h=np.sqrt(max(r1*r1-a*a,0)); e=(o2-o1)/d; p=o1+a*e
    return [p+1j*h*e,p-1j*h*e]
def cands2(X,rng):
    C=list(candidates(X,rng,maxc=8000))
    MC=mirror_circles(X,rng,300)
    for i in range(len(MC)):
        for j in range(i+1,len(MC)): C+=inter(MC[i],MC[j])
    C=np.array(C); C=C[np.isfinite(C)]; C=C[np.abs(C)<20]
    if len(C)>20000: C=C[rng.choice(len(C),20000,replace=False)]
    return gpfilter(X,C)
seed=int(sys.argv[1]); rng=np.random.default_rng(seed)
X=rng.normal(size=5)+1j*rng.normal(size=5)
while len(X)<37:
    P,ang=pair_tables(X); C=cands2(X,rng)
    if len(C)==0: X=np.r_[X,rng.normal()+1j*rng.normal()]; continue
    g=gain_add(X,P,ang,C)
    for c in np.argsort(-g)[:30]:
        Z=np.r_[X,C[c]]
        if len(Z)<13 or mcf(Z)[0]<=12: X=Z; break
    else: X=np.r_[X,rng.normal()+1j*rng.normal()]
    print(len(X),fastM(X),int(g.max())); sys.stdout.flush()
np.save("build_%d.npy"%seed,X); print("final",fastM(X),gpvals(X)[:2],mcf(X)[0])
