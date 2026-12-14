
import numpy as np, sys, itertools, json
# Two (or more) Hamiltonian chord-cycle classes at vertex a=0 on 36 points.
# Cycle with order s (list of point indices), radius free: unknowns Y (n x 2), u (centre o_0) per cycle.
# Q_j = sum_{i<j} (-1)^i y_{s(i)};  eqs: |Q_j|^2 - 2<u,Q_j> = 0 (j=1..n-1),  Q_n = 0 (2 eqs).
n=36
def unpack(z,nc):
    Y=z[:2*n].reshape(n,2); U=z[2*n:].reshape(nc,2); return Y,U
def resid_jac(z,orders):
    nc=len(orders); Y,U=unpack(z,nc)
    R=[]; J=[]
    for c,s in enumerate(orders):
        sg=np.array([(-1)**i for i in range(n)],float)
        # Q_j as linear map of Y: A_j (n x n coefficient per point)
        Q=np.zeros(2); A=np.zeros(n)
        for j in range(1,n+1):
            i=j-1; Q=Q+sg[i]*Y[s[i]]; A=A.copy(); A[s[i]]+=sg[i]
            if j<n:
                u=U[c]
                R.append(Q@Q-2*u@Q)
                row=np.zeros(len(z))
                g=2*Q-2*u  # d/dQ
                for p in np.nonzero(A)[0]:
                    row[2*p:2*p+2]+=A[p]*g
                row[2*n+2*c:2*n+2*c+2]=-2*Q
                J.append(row)
            else:
                for d in range(2):
                    R.append(Q[d]); row=np.zeros(len(z))
                    for p in np.nonzero(A)[0]: row[2*p+d]+=A[p]
                    J.append(row)
    # gauge: y_0 = (1,0)
    R.append(Y[0,0]-1); R.append(Y[0,1])
    row=np.zeros(len(z)); row[0]=1; J.append(row); row=np.zeros(len(z)); row[1]=1; J.append(row)
    return np.array(R),np.array(J)
def lm(z,orders,it=400):
    lam=1e-3
    r,J=resid_jac(z,orders); f=r@r
    for k in range(it):
        A=J.T@J; g=J.T@r
        dz=-np.linalg.solve(A+lam*np.diag(np.diag(A)+1e-12),g)
        z2=z+dz; r2,J2=resid_jac(z2,orders); f2=r2@r2
        if f2<f: z,r,J,f=z2,r2,J2,f2; lam=max(lam/3,1e-12)
        else: lam*=4
        if f<1e-26 or lam>1e12: break
    return z,f
def gp(Y):
    P=np.vstack([np.zeros(2),Y]); m=len(P)
    sc=np.max(np.abs(P))
    mincol=1e9
    for i,j,k in itertools.combinations(range(m),3):
        a=P[j]-P[i]; b=P[k]-P[i]
        s=abs(a[0]*b[1]-a[1]*b[0])/(np.linalg.norm(a)*np.linalg.norm(b)); mincol=min(mincol,s)
    # concyclic: lifted det
    L=np.c_[P,(P**2).sum(1),np.ones(m)]
    minc=1e9
    for q in itertools.combinations(range(m),4):
        M=L[list(q)]
        d=abs(np.linalg.det(M))
        # normalise by product of pairwise distances^? use scale-free: det / (prod of norms of rows of centered)
        pts=P[list(q)]; ds=[np.linalg.norm(pts[x]-pts[y]) for x,y in itertools.combinations(range(4),2)]
        minc=min(minc,d/(np.prod(ds)**(2/3)*1.0))
    return mincol,minc
def radius(z,orders,c):
    Y,U=unpack(z,len(orders)); return np.linalg.norm(U[c])
if __name__=="__main__":
    mode=sys.argv[1]; seed=int(sys.argv[2]); rng=np.random.default_rng(seed)
    nc=int(sys.argv[3]) if len(sys.argv)>3 else 2
    res=[]
    for trial in range(int(sys.argv[4]) if len(sys.argv)>4 else 10):
        orders=[list(range(n))]
        for c in range(1,nc):
            if mode=="random": orders.append([int(t) for t in rng.permutation(n)])
            else:
                st=int(mode); orders.append([(st*i+c-1)%n for i in range(n)])
        # start: exact cycle-1 config from random inscribed polygon
        th=np.sort(rng.uniform(0,2*np.pi,n)); O=np.c_[np.cos(th),np.sin(th)]
        Y=O+np.roll(O,-1,axis=0)
        Y=Y+0.3*rng.normal(size=Y.shape)
        # gauge: rotate/scale so Y0=(1,0)
        w=Y[0,0]+1j*Y[0,1]; Yc=(Y[:,0]+1j*Y[:,1])/w; Y=np.c_[Yc.real,Yc.imag]
        U=rng.normal(size=(nc,2))
        z=np.r_[Y.ravel(),U.ravel()]
        z,f=lm(z,orders)
        out={"trial":trial,"f":float(f)}
        if f<1e-20:
            Y,U=unpack(z,nc)
            mc,mq=gp(Y)
            dmin=min(np.linalg.norm(Y[i]-Y[j]) for i,j in itertools.combinations(range(n),2))
            out.update(radii=[float(np.linalg.norm(u)) for u in U],mincol=float(mc),minconc=float(mq),dmin=float(dmin),scale=float(np.abs(Y).max()))
            np.save(f"sol_{mode}_{nc}_{seed}_{trial}.npy",z); json.dump(orders,open(f"ord_{mode}_{nc}_{seed}_{trial}.json","w"))
        print(json.dumps(out),flush=True)
