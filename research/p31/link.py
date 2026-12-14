
import numpy as np, sys, itertools, math
sys.path.insert(0,'../p10'); sys.path.insert(0,'../p17')
import warnings; warnings.filterwarnings('ignore')
from lib import rho_pairs, classes
def toR(P): return np.c_[P.real,P.imag]
def conics(X,tol=1e-8):
    n=len(X); R=toR(X)
    V=np.c_[R[:,0]**2-R[:,1]**2, 2*R[:,0]*R[:,1], R[:,0], R[:,1], np.ones(n)]
    Vn=V/np.linalg.norm(V,axis=1,keepdims=True)
    Q=np.array(list(itertools.combinations(range(n),4)))
    u,s,vt=np.linalg.svd(Vn[Q])
    seen={}
    for k in np.nonzero(s[:,-1]>1e-9*s[:,0])[0]:
        c=vt[k,-1]; on=tuple(np.nonzero(np.abs(Vn@c)<tol)[0])
        if on in seen or len(on)<8: continue
        A,B,D,E,F=c
        if abs(A)+abs(B)<1e-12: continue
        cen=complex(-(A*D+B*E),A*E-B*D)/(2*(A*A+B*B))
        pairs=[]; used=set()
        for i,j in itertools.combinations(on,2):
            if i in used or j in used: continue
            if abs(X[i]+X[j]-2*cen)<1e-7*max(1,np.abs(X).max()): pairs.append((i,j)); used|={i,j}
        seen[on]=(len(on)-len(pairs),pairs,cen,c)
    return seen
for f in sys.argv[1:]:
    Y=np.load(f); X=np.concatenate([[0],1/np.conj(Y)])
    I,J,rho=rho_pairs(Y); cl=classes(rho,1e-9)
    big=[c for c in cl if len(c)>=13]
    print('==',f,'class sizes>=13:',[len(c) for c in big])
    con=conics(X)
    rich=sorted(con.items(),key=lambda t:-t[1][0])[:4]
    for on,(cf,pairs,cen,c) in rich:
        print(' conic: n=%d centrefree=%d pairs=%s through a(0)? %s centre=%s'%(len(on),cf,pairs,0 in on,np.round(cen,4)))
        for c2 in big:
            verts=set(); 
            for e in c2: verts|={I[e]+1,J[e]+1}
            edges=[(I[e]+1,J[e]+1) for e in c2]
            inside=sum(1 for (p,q) in edges if p in on and q in on)
            print('   class k=%d verts=%d  verts on conic=%d  edges with both ends on conic=%d'%(len(c2),len(verts),len(verts&set(on)),inside))
