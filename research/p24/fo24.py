# P24: first-order analysis of PARTIAL class retention near the regular 36-gon (inverted frame, a = O)
import numpy as np, itertools, sys, time
sys.path.insert(0,'../p17')
from lib import rho_pairs, jac_rho
n=36
Y0=np.exp(2j*np.pi*np.arange(n)/n)
I,J,rho0=rho_pairs(Y0)
step=np.minimum(J-I,n-(J-I))
J0=jac_rho(Y0,I,J)
eid={(int(i),int(j)):e for e,(i,j) in enumerate(zip(I,J))}
def E(i,j):
    i%=n;j%=n
    return eid[(min(i,j),max(i,j))]
# degeneracy gradients: all 58905 quads (concyclic) + 18 diameters (collinear with O)
def build_G():
    Q=np.array(list(itertools.combinations(range(n),4)))
    a,b,c,d=(Y0[Q[:,k]] for k in range(4))
    cr=(a-c)*(b-d)/((a-d)*(b-c))
    w=[1/(a-c)-1/(a-d), 1/(b-d)-1/(b-c), -1/(a-c)+1/(b-c), -1/(b-d)+1/(a-d)]
    G=np.zeros((len(Q)+18,2*n))
    r=np.arange(len(Q))
    for k in range(4):
        z=cr*w[k]/np.abs(cr)
        np.add.at(G,(r,2*Q[:,k]),z.imag); np.add.at(G,(r,2*Q[:,k]+1),z.real)
    for i in range(18):
        j=i+18; p=Y0[i];q=Y0[j]
        # Im(conj(p) q): d/dp_x = -q.imag? compute numerically
        for k,(idx,sgn) in enumerate(((i,0),(j,1))):
            pass
        # f=px*qy-py*qx
        G[len(Q)+i,2*i]=q.imag; G[len(Q)+i,2*i+1]=-q.real
        G[len(Q)+i,2*j]=-p.imag; G[len(Q)+i,2*j+1]=p.real
    G/=np.linalg.norm(G,axis=1)[:,None]
    return G,Q
T=np.zeros((2*n,2))  # trivial: rotation, scale
T[0::2,0]=-Y0.imag;T[1::2,0]=Y0.real;T[0::2,1]=Y0.real;T[1::2,1]=Y0.imag
T,_=np.linalg.qr(T)
def rows_for(S):
    """S: list of lists of edges, each list = one retained equal-rho group"""
    R=[]
    for g in S:
        for e in g[1:]: R.append(J0[e]-J0[g[0]])
    return np.array(R) if R else np.zeros((0,2*n))
def nullspace(R,tol=1e-9):
    if len(R)==0: return np.eye(2*n)
    u,s,vt=np.linalg.svd(R)
    rk=(s>tol*s[0]).sum()
    return vt[rk:].T
def nontriv(N):
    B=N-T@(T.T@N); u,s,vt=np.linalg.svd(B,full_matrices=False); return u[:,s>1e-8]
def forced(G,N):
    NT=nontriv(N)
    if NT.shape[1]==0: return None
    return int((np.abs(G@NT).max(axis=1)<1e-9).sum())
def arc(s,start,length):
    return [E(start+t,start+t+s) for t in range(length)]
def implied(N,tol=1e-8):
    """which polygon equalities hold to first order on N: returns per class s the max group size of chords with equal drho"""
    D=J0@N   # 630 x d
    out={}
    for s in range(1,18):
        es=np.where(step==s)[0]
        # group chords by equal derivative vectors
        groups=[]
        for e in es:
            for g in groups:
                if np.abs(D[e]-D[g[0]]).max()<tol: g.append(e);break
            else: groups.append([e])
        out[s]=max(groups,key=len)
    return out
def Lgroup(g):
    k=len(g); deg={}
    for e in g:
        for v in (I[e],J[e]): deg[v]=deg.get(v,0)+1
    return k*max(k-12,0)+21*sum(1 for v in deg.values() if v>=2)
