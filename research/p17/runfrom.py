
import numpy as np, sys
from build import *
f=sys.argv[1]; a=int(sys.argv[2]); thr=float(sys.argv[3]); tm=float(sys.argv[4])
X=np.load('/workspace/p16-erdos827/research/p10/'+f)
Y0=1/np.conj(np.delete(X,a)-X[a])
print('start',value(Y0,1e-9,ret=True)[:3],'gp',gp_margin(Y0),flush=True)
C0=start_classes(Y0)
Y,cE=build(0,tm,gpthr=thr,Y0=Y0,C0=C0)
L=value(Y,1e-9,ret=True)
print(f,a,'-> L',L[0],'EX',L[1],'D',L[2],'gp',gp_margin(Y),flush=True)
np.save('from_%s_%d.npy'%(f[:-4],a),Y)
