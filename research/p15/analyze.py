
import sys; sys.path.insert(0,'.'); sys.path.insert(0,'/workspace/p5/scratch')
import numpy as np, itertools
from p5_eval import radii, TRI, classes
from lib15 import mirror_res
def analyze(f,tol=1e-9):
    P=np.load(f); P=P-P.mean(0); P/=np.abs(P).max()
    R=radii(P); tri_id={t:i for i,t in enumerate(TRI)}
    out=[]
    for a in range(37):
        idx=[i for i,t in enumerate(TRI) if a in t]
        EXa=0; s=[]
        for cl in classes(R,idx,tol):
            c=len(cl)
            if c>=13:
                pairs=[tuple(x for x in TRI[i] if x!=a) for i in cl]
                from collections import Counter
                mult=Counter(p for bc in pairs for p in itertools.combinations(bc,2))
                shared=sum(1 for m in mult.values() if m>=2)
                # mirror pairs among triangles sharing an edge
                mp=0; same=0
                for e,m in mult.items():
                    if m>=2:
                        aps=[bc[[0,1][bc.index(e[0])]] if False else [x for x in bc if x not in e][0] for bc in pairs if e[0] in bc and e[1] in bc]
                        for x,y in itertools.combinations(aps,2):
                            if abs(mirror_res(P,np.array([[e[0],e[1],x,y]])))[0]<1e-8: mp+=1
                            else: same+=1
                EXa+=c*(c-12); s.append((c,shared,mp,same))
        if s: out.append((a,EXa,s))
    return out
for f in sys.argv[1:]:
    o=analyze(f); ex=[x[1] for x in o]
    print(f, 'sum EXa',sum(ex),'max EXa',max(ex) if ex else 0, 'per vertex (class size, #edges shared within class, mirror-type apex pairs, nonmirror):', o)
