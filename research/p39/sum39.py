# P39: per big class, 4-cycles split by conic centre; plus C3 / mirror free-merge demo
import numpy as np, sys, itertools
sys.path.insert(0,'/workspace/p39-erdos827/research/p34')
from an34 import load, classes, circR
def cyc4(g):
    adj={}
    for _,i,j in g: adj.setdefault(i,set()).add(j); adj.setdefault(j,set()).add(i)
    out={}
    for v in adj:
        for w,z in itertools.combinations(sorted(adj[v]),2):
            for u in (adj[w]&adj[z])-{v}: out[tuple(sorted((v,w,u,z)))]=(v,w,u,z)
    return list(out.values())
for f in sys.argv[1:]:
    X=load(f); a=X[0]; G=classes(X); cents=[]
    rows=[]
    for g in G:
        if len(g)<13: continue
        cy=cyc4(g); cs={}
        for (v,w,u,z) in cy:
            c=(X[v]+X[u])/2
            for j,cc in enumerate(cents):
                if abs(cc-c)<1e-9: break
            else: cents.append(c); j=len(cents)-1
            cs[j]=cs.get(j,0)+1
        rows.append((len(g),len(cy),dict(sorted(cs.items()))))
    print(f.split('/')[-1].replace('_mp40.txt',''),'| big classes (k, q, q per conic id):',rows)
# C3 demo: random C3-symmetric set about a=0, 12 orbits
rng=np.random.default_rng(39); w=np.exp(2j*np.pi/3)
B=rng.normal(size=12)+1j*rng.normal(size=12)
X=np.concatenate([[0],B,B*w,B*w*w]); G=classes(X,1e-10)
sz=sorted({len(g) for g in G})
M=lambda c: abs(np.linalg.det(np.array([[z.real,z.imag,abs(z)**2,1] for z in c])))
mc=min(M([X[i] for i in c]) for c in itertools.combinations(range(1,37),4))
print('C3 demo: class sizes',sz,'#classes',len(G),'min concyclic det (excluding a) %.1e'%mc)
