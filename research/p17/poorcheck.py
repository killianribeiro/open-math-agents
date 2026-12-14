
import numpy as np, sys
sys.path.insert(0,'../p10')
import warnings; warnings.filterwarnings('ignore')
from t import fastM, mcf, gpvals
for f in sys.argv[1:]:
    Y=np.load(f); X=np.concatenate([[0],1/np.conj(Y)])
    b,con=mcf(X)
    print(f,'mcf (max centre-free subset on a rectangular conic; poor case needs <=12):',b,' fastM (mirror pairs M):',fastM(X),' gp',gpvals(X)[:2],flush=True)
