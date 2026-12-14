
import numpy as np, sys
sys.path.insert(0,'.')
from lib import *
exec(open('nullodd.py').read().split('# express')[0].replace('print(s[-8:])',''))
ang=2*np.pi*np.arange(n)/n
def vec(d): 
    v=np.zeros(72); v[0::2]=d.real; v[1::2]=d.imag; return v
even=(np.arange(n)%2==0)
known=[vec(1j*Y), vec(Y), vec(Y*even), vec(1j*Y*even)]
K=np.array(known).T
# residual of nullspace after removing known
Q,_=np.linalg.qr(K)
R=N-Q@(Q.T@N)
u2,s2,vt2=np.linalg.svd(R)
print('sing of residual',s2[:6])
w=u2[:,0]; d=w[0::2]+1j*w[1::2]
rad=(d*Y.conjugate()).real; tan=(d*Y.conjugate()).imag
for nm,x in (('rad',rad),('tan',tan)):
    F=np.fft.fft(x)/n
    print(nm,[ (k,round(abs(F[k]),3)) for k in range(n) if abs(F[k])>1e-6])
