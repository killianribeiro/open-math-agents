
import numpy as np, sys, itertools
sys.path.insert(0,'.')
from lib import *
n=36
Y=np.exp(2j*np.pi*np.arange(n)/n)
I,J,rho=rho_pairs(Y)
step=(J-I)%n; step=np.minimum(step,n-step)
Jm=jac_rho(Y,I,J)
def nullbasis(A,tol=1e-8):
    u,s,vt=np.linalg.svd(A)
    r=(s>tol*s[0]).sum()
    return vt[r:].T
N={}
for j in range(1,18):
    g=np.where(step==j)[0]
    A=np.array([Jm[e]-Jm[g[0]] for e in g[1:]])
    N[j]=nullbasis(A)
# trivial subspace T: rotation, scale
T=np.zeros((72,2))
T[0::2,0]=-Y.imag;T[1::2,0]=Y.real
T[0::2,1]=Y.real;T[1::2,1]=Y.imag
T,_=np.linalg.qr(T)
best={}
def inter(B,j):
    # intersect span(B) with N[j]: solve B c in N[j] -> (I - Nj Nj^T) B c=0
    P=np.eye(72)-N[j]@N[j].T
    M=P@B
    u,s,vt=np.linalg.svd(M)
    r=(s>1e-8).sum() if len(s) else 0
    C=vt[r:].T
    return B@C
count=0
res={}
def dfs(start,B,S):
    global count
    d=B.shape[1]
    if d<=2: return
    k=len(S)
    if k not in res or True:
        res.setdefault(k,[]).append((d,tuple(S)))
    for j in range(start,18):
        B2=inter(B,j)
        if B2.shape[1]>2: dfs(j+1,B2,S+[j])
B0=np.eye(72)
dfs(1,B0,[])
for k in sorted(res): 
    ds=sorted(res[k],reverse=True)[:3]
    print(k,'subsets with nullity>2:',len(res[k]),'examples',ds)
