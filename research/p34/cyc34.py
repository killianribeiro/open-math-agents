# P34: for each class with a 4-cycle, attribute each 4-cycle to its rectangular conic (a,x,x',y,y'), check parallelogram,
# and group 4-cycles of a class by conic.
import numpy as np, sys
sys.path.insert(0,'/workspace/p34-erdos827/research/p34')
from an34 import load, classes, comps, rect_conic
for f in sys.argv[1:]:
    X=load(f); a=X[0]; G=classes(X)
    conics=[]  # list of (coeff vector normalised)
    def cid(v):
        v=v/np.linalg.norm(v); v=v*np.sign(v[np.argmax(abs(v))])
        for i,w in enumerate(conics):
            if np.linalg.norm(v-w)<1e-6: return i
        conics.append(v); return len(conics)-1
    print(f)
    for g in G:
        k=len(g)
        if k<5: continue
        cs,adj=comps(g)
        # find 4-cycles: components that are cycles with 4 edges
        seen=set(); info=[]
        for v in adj:
            if v in seen: continue
            st=[v]; c=[]; seen.add(v)
            while st:
                u=st.pop(); c.append(u)
                for w in adj[u]:
                    if w not in seen: seen.add(w); st.append(w)
            e=sum(len(adj[u]) for u in c)//2
            if e==len(c)==4:
                x=c[0]; y,y2=adj[x]; x2=[w for w in adj[y] if w!=x][0]
                par=abs(X[x]+X[x2]-X[y]-X[y2])
                v,s=rect_conic([a,X[x],X[x2],X[y],X[y2]])
                # rectangular: our basis is already rectangular (A(x^2-y^2)+2Bxy+...), residual s[-1]
                info.append((cid(v),round(float(par),12),float(s[-1])))
            else: info.append(('comp',e,len(c)))
        print('  k',k,info)
