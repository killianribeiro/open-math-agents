import numpy as np
def make_eq(n,classes):
    E=[(k,i,j) for k,c in enumerate(classes) for (i,j) in c]
    K=np.array([e[0] for e in E]); I=np.array([e[1] for e in E]); J=np.array([e[2] for e in E])
    def unpack(x):
        p=np.r_[x[0],0.0,x[1:2*n-1]].reshape(n,2); rho=np.r_[1.0,x[2*n-1:]]; return p,rho
    def res(x):
        p,rho=unpack(x); u=p[I]; v=p[J]
        cr=u[:,0]*v[:,1]-u[:,1]*v[:,0]; dl2=((u-v)**2).sum(1)
        return cr*cr/dl2/rho[K]**2-1.0
    return res,unpack,len(E)
