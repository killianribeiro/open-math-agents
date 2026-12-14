import numpy as np, sys
sys.path.insert(0,'../p10')
import warnings; warnings.filterwarnings('ignore')
from t import mcf, gpvals
for f in sys.argv[1:]:
    P=np.loadtxt(f); X=P[:,0]+1j*P[:,1]
    b,con=mcf(X); print(f,'mcf',b,'top',con[:3],'gp',gpvals(X)[:2],flush=True)
