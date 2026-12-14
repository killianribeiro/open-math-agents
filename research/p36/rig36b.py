
import numpy as np, sys, os
sys.path.insert(0,'/workspace/p36-erdos827/research/p36'); sys.path.insert(0,'/workspace/p36-erdos827/research/p34')
from an34 import load, classes
from rig36 import gradR
def rank(J,tol):
    s=np.linalg.svd(J,compute_uv=False); return int((s>tol*s[0]).sum()), s
for f in sys.argv[1:]:
    X=load(f); G=classes(X); comp_rows=[]; all_rows=[]; M=0
    for g in G:
        if len(g)<2: continue
        grads={ (i,j): gradR(X,0,i,j)/r for r,i,j in g }
        adj={}
        for _,i,j in g: adj.setdefault(i,[]).append((i,j)); adj.setdefault(j,[]).append((i,j))
        # union-find over edges: edges sharing a vertex are in the same component
        par={e:e for e in grads}
        def fd(e):
            while par[e]!=e: par[e]=par[par[e]]; e=par[e]
            return e
        for v,es in adj.items():
            if len(es)==2:
                comp_rows.append(grads[es[0]]-grads[es[1]]); par[fd(es[0])]=fd(es[1])
        roots=sorted({fd(e) for e in grads}); M+=len(roots)-1
        e0=list(grads)[0]
        for e in list(grads)[1:]: all_rows.append(grads[e]-grads[e0])
    for tol in (1e-9,1e-7):
        rc,_=rank(np.array(comp_rows),tol); ra,_=rank(np.array(all_rows),tol)
        print(os.path.basename(f),'tol',tol,'D(incidence eqs)',len(comp_rows),'rank_comp',rc,'merges M',M,'rank_all',ra,'rank gain from merges',ra-rc)
