
import numpy as np, sys, itertools
sys.path.insert(0,'.')
from lib import *
n=36
Y=np.exp(2j*np.pi*np.arange(n)/n)
I,J,rho=rho_pairs(Y)
step=(J-I)%n; step=np.minimum(step,n-step)
Jm=jac_rho(Y,I,J)
rows=[]
for j in range(1,18,2):
    g=np.where(step==j)[0]
    rows+= [Jm[e]-Jm[g[0]] for e in g[1:]]
A=np.array(rows)
u,s,vt=np.linalg.svd(A)
print(s[-8:])
N=vt[-5:].T
# express in radial/tangential per point
Yc=Y
for k in range(5):
    v=N[:,k]; d=v[0::2]+1j*v[1::2]
    rad=(d*Yc.conjugate()).real; tan=(d*Yc.conjugate()).imag
    print('vec',k); print(' rad',np.round(rad[:6],3),'...'); print(' tan',np.round(tan[:6],3))
# project out trivial and find structure: fit rad = a+b*(-1)^i + c cos.. , tan likewise
