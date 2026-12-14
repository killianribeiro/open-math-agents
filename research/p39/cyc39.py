# P39: structure of 4-cycles inside one radius class (a = X[0])
import numpy as np, sys, itertools
sys.path.insert(0,'/workspace/p39-erdos827/research/p34')
from an34 import load, classes, comps
def cycles4(g):
    adj={}
    for _,i,j in g: adj.setdefault(i,set()).add(j); adj.setdefault(j,set()).add(i)
    out=set()
    for v in adj:
        for w in adj[v]:
            for u in adj[w]:
                if u==v: continue
                for z in adj[u]:
                    if z in (v,w): continue
                    if v in adj[z]: out.add(frozenset([v,w,u,z]) if False else tuple(sorted([v,w,u,z])))
    res=[]
    for c in out:
        # order the cycle
        s=list(c); v=s[0]; nb=sorted(adj[v]&set(s)); 
        if len(nb)!=2: continue
        w,z=nb; u=[t for t in s if t not in (v,w,z)][0]
        res.append((v,w,u,z))
    return res
def centres(a,r,x):
    # two centres o of radius-r circles through a and x
    m=(a+x)/2; d=abs(x-a)/2; h=np.sqrt(max(r*r-d*d,0)); n=1j*(x-a)/abs(x-a)
    return m+h*n, m-h*n
f=sys.argv[1]; X=load(f); a=X[0]; G=classes(X)
key=lambda z: (round(z.real,7),round(z.imag,7))
Xset={key(z):i for i,z in enumerate(X)}
for g in sorted(G,key=len,reverse=True)[:6]:
    k=len(g); r=g[0][0]; cs=cycles4(g)
    print('class k',k,'r %.6f'%r,'#4cyc',len(cs))
    for (v,w,u,z) in cs:
        c=(X[v]+X[u])/2; c2=(X[w]+X[z])/2
        print('   cyc',(v,w,u,z),'centre %.6f%+.6fi'%(c.real,c.imag),'chk %.1e'%abs(c-c2))
