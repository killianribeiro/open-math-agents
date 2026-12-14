# P34: scan configurations (npy inverted-frame Y, a=origin, or mp40 txt original frame): D, EX, N13, N19, B19, L, mcf
import numpy as np, sys, glob
sys.path.insert(0,'/workspace/p34-erdos827/research/p34'); sys.path.insert(0,'/workspace/p34-erdos827/research/p10')
import warnings; warnings.filterwarnings('ignore')
from an34 import classes, comps
from t import mcf
def loadany(f):
    if f.endswith('.txt'):
        P=np.loadtxt(f); return P[:,0]+1j*P[:,1]
    Y=np.load(f); Y=np.asarray(Y)
    if Y.dtype!=complex: Y=Y[:len(Y)//2]+1j*Y[len(Y)//2:] if Y.ndim==1 else Y[:,0]+1j*Y[:,1]
    return np.concatenate([[0],1/np.conj(Y)])
for f in sys.argv[1:]:
    try:
        X=loadany(f)
        if len(X)!=37: print(f,'skip n',len(X)); continue
        G=classes(X,1e-9)
        D=EX=N13=N19=B19=0; ks=[]
        for g in G:
            k=len(g); cs,adj=comps(g); D+=sum(1 for v in adj if len(adj[v])==2); EX+=k*max(0,k-12)
            if k>=13: N13+=k
            if k>=19: N19+=k; B19+=1
            ks.append(k)
        m,_=mcf(X)
        ks.sort(reverse=True)
        print(f'{f} D={D} EX={EX} N13={N13} N19={N19} B19={B19} L={EX+21*D} G={18*N19+21*D} G13={6*N13+18*N19+21*D} mcf={m} top={ks[:4]}',flush=True)
    except Exception as e: print(f,'ERR',e)
