import numpy as np, sys, time
sys.path.insert(0,'../p10'); sys.path.insert(0,'../p17')
import warnings; warnings.filterwarnings('ignore')
from t import mcf
from lib import value
Y=np.load(sys.argv[1]); X=np.concatenate([[0],1/np.conj(Y)])
t=time.time(); print(mcf(X)[0], time.time()-t, value(Y,1e-9,ret=True)[:3], sorted([k for k,d in value(Y,1e-9,ret=True)[3]],reverse=True)[:6])
