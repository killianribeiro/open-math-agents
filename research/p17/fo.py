
import numpy as np, sys, itertools, random, time
sys.path.insert(0,'.')
from lib import *
n=36
Y=np.exp(2j*np.pi*np.arange(n)/n)
I,J,rho=rho_pairs(Y)
step=(J-I)%n; step=np.minimum(step,n-step)
Jm=jac_rho(Y,I,J)
cls=[np.where(step==j)[0] for j in range(1,18)]
# concyclic gradients
def concyc_grads(Y):
    n=len(Y); Q=np.array(list(itertools.combinations(range(n),4)))
    P=np.stack([Y.real,Y.imag],1)
    rows=np.ones((len(Q),4,4))
    for t in range(4):
        pt=P[Q[:,t]]
        rows[:,t,0]=pt[:,0]**2+pt[:,1]**2; rows[:,t,1]=pt[:,0]; rows[:,t,2]=pt[:,1]
    G=np.zeros((len(Q),72))
    for t in range(4):
        pt=P[Q[:,t]]
        cof=np.zeros((len(Q),4))
        for c in range(4):
            rr=[u for u in range(4) if u!=t]; cc=[u for u in range(4) if u!=c]
            sub=rows[:,rr][:,:,cc]
            cof[:,c]=((-1)**(t+c))*np.linalg.det(sub)
        gx=cof[:,0]*2*pt[:,0]+cof[:,1]; gy=cof[:,0]*2*pt[:,1]+cof[:,2]
        np.add.at(G,(np.arange(len(Q)),2*Q[:,t]),gx)
        np.add.at(G,(np.arange(len(Q)),2*Q[:,t]+1),gy)
    return Q,G
def cross_grads(Y,pairs):
    P=np.stack([Y.real,Y.imag],1); H=np.zeros((len(pairs),72))
    for r,(i,j) in enumerate(pairs):
        H[r,2*i]=P[j,1];H[r,2*i+1]=-P[j,0];H[r,2*j]=-P[i,1];H[r,2*j+1]=P[i,0]
    return H
if __name__=="__main__":
    Q,G=concyc_grads(Y)
    print('G shape',G.shape,'max|det| at regular',0)
    # sanity: defect invariant under rotation/scale
    rot=np.zeros(72);rot[0::2]=-Y.imag;rot[1::2]=Y.real
    sc=np.zeros(72);sc[0::2]=Y.real;sc[1::2]=Y.imag
    print('rot,scale invariance',abs(G@rot).max(),abs(G@sc).max())
    print('norm range',np.linalg.norm(G,axis=1).min(),np.linalg.norm(G,axis=1).max())
    print('rank G',np.linalg.matrix_rank(G[::7]))
    np.save('G36.npy',G)
