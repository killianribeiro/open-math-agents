
import numpy as np, sys
sys.path.insert(0,'.')
exec(open('subsets36.py').read().split('count=0')[0])
G=np.load('G36.npy')
H=None
out={}
def dfs2(start,B,S):
    d=B.shape[1]
    if d<=2: return
    k=len(S)
    if k>=4:
        # nontrivial part: remove trivial span
        BB=B-T@(T.T@B)
        u,s,vt=np.linalg.svd(BB,full_matrices=False)
        NT=u[:,s>1e-8]
        defect=np.abs(G@NT).max() if NT.shape[1] else 0
        out.setdefault(k,[]).append((defect,d,tuple(S)))
    for j in range(start,18):
        B2=inter(B,j)
        if B2.shape[1]>2: dfs2(j+1,B2,S+[j])
dfs2(1,np.eye(72),[])
for k in sorted(out):
    ds=out[k]
    print('k=%d: #subsets %d, max first-order concyclic defect over all (norm-1 nontrivial dirs, all 58905 quads): %.2e ; nullities %s'%(k,len(ds),max(x[0] for x in ds),sorted(set(x[1] for x in ds))))
