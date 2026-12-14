
import numpy as np, sys
sys.path.insert(0,'../p17')
from lib import rho_pairs, classes
for f in sys.argv[1:]:
    Y=np.load(f); I,J,rho=rho_pairs(Y); cl=classes(rho,1e-9)
    print('==',f, sorted([len(c) for c in cl],reverse=True)[:8])
    for c in sorted(cl,key=len,reverse=True)[:4]:
        print(len(c), sorted([(int(I[e])+1,int(J[e])+1) for e in c]))
