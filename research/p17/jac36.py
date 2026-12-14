
import numpy as np, sys
sys.path.insert(0,'.')
from lib import *
n=36
Y=np.exp(2j*np.pi*np.arange(n)/n)
I,J,rho=rho_pairs(Y)
step=(J-I)%n; step=np.minimum(step,n-step)
Jm=jac_rho(Y,I,J)
def null_dim(rows_groups):
    rows=[]
    for g in rows_groups:
        g=list(g)
        for e in g[1:]: rows.append(Jm[e]-Jm[g[0]])
    A=np.array(rows)
    s=np.linalg.svd(A,compute_uv=False)
    r=(s>1e-8*s[0]).sum()
    return 2*n-r
groups={j:np.where(step==j)[0] for j in range(1,18)}
print('all 17 classes: nullspace dim',null_dim(groups.values()))
for j in range(1,18): print(j,'alone',null_dim([groups[j]]),end='; ')
print()
import random
for k in [2,3,4,5,6,8,9,12]:
    res=[]
    for _ in range(20):
        S=random.sample(range(1,18),k)
        res.append(null_dim([groups[j] for j in S]))
    print(k,'classes: nullity min/max',min(res),max(res))
