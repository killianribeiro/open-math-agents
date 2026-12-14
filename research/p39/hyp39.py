# P39: parametrise each 4-cycle conic as (t,1/t) and test the circumradius law and the class matchings
import numpy as np, sys, itertools
sys.path.insert(0,'/workspace/p39-erdos827/research/p34')
from an34 import load, classes, circR
f=sys.argv[1]; X=load(f); a=X[0]; n=len(X); G=classes(X)
key=lambda z:(round(z.real,7),round(z.imag,7)); idx={key(z):i for i,z in enumerate(X)}
def cyc4(g):
    adj={}
    for _,i,j in g: adj.setdefault(i,set()).add(j); adj.setdefault(j,set()).add(i)
    out={}
    for v in adj:
        for w,z in itertools.combinations(sorted(adj[v]),2):
            for u in (adj[w]&adj[z])-{v}: out[tuple(sorted((v,w,u,z)))]=(v,w,u,z)
    return list(out.values())
cen={}
for gi,g in enumerate(G):
    if len(g)<2: continue
    for (v,w,u,z) in cyc4(g):
        c=(X[v]+X[u])/2; cen.setdefault(key(c),[c,[]])[1].append((gi,frozenset((v,u)),frozenset((w,z))))
for kc,(c,cl) in cen.items():
    pairs=sorted({p for _,p1,p2 in cl for p in (p1,p2)},key=lambda p:min(p))
    if len(pairs)<4: continue
    pts=[a]+[X[i] for p in pairs for i in p]
    M=np.array([[((z-c)**2).real,((z-c)**2).imag,1] for z in pts]); u,s,vt=np.linalg.svd(M)
    A_,B_,F_=vt[-1]; alpha=A_-1j*B_; kap=-F_   # Re(alpha (z-c)^2) = kap
    lam=np.sqrt(alpha/kap)
    def tpar(z):
        w=lam*(z-c); return (w.real+w.imag)  # u+v; then u-v = 1/t when u^2-v^2=1
    print('conic centre %.5f%+.5fi'%(c.real,c.imag),'#pairs',len(pairs),'fit sv',s[-1])
    t0=tpar(a); A=t0*t0
    T={p:tpar(X[min(p)])**2 for p in pairs}
    # check circumradius law on a few cycles
    sc=2*abs(alpha/kap)
    errs=[]
    for gi,p1,p2 in cl:
        i=min(p1); j=min(p2); t1=tpar(X[i]); t2=tpar(X[j])
        Rp2=(1+t0**2*t1**2)*(1+t0**2*t2**2)*(1+t1**2*t2**2)/(4*(t0*t1*t2)**2)
        errs.append(abs(Rp2/sc-circR(a,X[i],X[j])**2)/circR(a,X[i],X[j])**2)
    print('  max rel err of R^2 law %.1e'%max(errs),' A=t0^2=%.6f'%A)
    print('  T values:',' '.join('%d/%d:%.4f'%(min(p),max(p),T[p]) for p in pairs))
    bycls={}
    for gi,p1,p2 in cl: bycls.setdefault(gi,[]).append((T[p1],T[p2]))
    for gi,lst in bycls.items():
        if len(lst)>=2: print('   class',gi,'k',len(G[gi]),'matched (T,S):',' '.join('(%.4f,%.4f) TS=%.4f'%(x,y,x*y) for x,y in lst))
