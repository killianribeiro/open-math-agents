
import numpy as np, sys, json
sys.path.insert(0,'../p10'); sys.path.insert(0,'../p17')
import warnings; warnings.filterwarnings('ignore')
import build31 as B
from lib import value
from t import mcf, gpvals
spec=json.loads(sys.argv[1]); free=json.loads(sys.argv[2]); tag=sys.argv[3]
s=B.s0.copy()
def F_(s):
    X=B.build(s); out=[]
    for groups in spec:
        r=[B.R(X,B.pairs[i][0],B.pairs[j][0]) for i,j in groups]
        out+=list(np.log(np.array(r[1:]))-np.log(r[0]))
    return np.array(out)
for it in range(80):
    f=F_(s)
    if np.abs(f).max()<1e-14: break
    Jm=np.zeros((len(f),len(free)))
    for m,k in enumerate(free):
        ds=np.zeros_like(s); ds[k]=1e-7*max(1,abs(s[k])); Jm[:,m]=(F_(s+ds)-f)/ds[k]
    step=np.linalg.lstsq(Jm,-f,rcond=None)[0]; lam=1.0
    while lam>1e-5:
        s2=s.copy(); s2[free]+=lam*step
        if np.abs(F_(s2)).max()<np.abs(f).max(): s=s2; break
        lam/=2
    else: break
X=B.build(s); Y=1/np.conj(X[1:])
L,EX,D,det=value(Y,1e-9,ret=True); g=gpvals(X)
print(tag,'resid',np.abs(F_(s)).max(),'L,EX,D',L,EX,D,'classes',sorted([k for k,d in det],reverse=True)[:6],'gp',g[:2],flush=True)
b,con=mcf(X); print(tag,'mcf',b,con[:3])
np.save('p31_%s.npy'%tag,Y)
