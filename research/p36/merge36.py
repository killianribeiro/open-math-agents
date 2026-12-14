
# P36: test of the "rank law": try to impose ONE extra merge (two radius classes at a forced equal) while keeping
# every existing class equality at a. Gauss-Newton (min-norm lstsq) in all 74 real coordinates.
import numpy as np, sys, itertools
sys.path.insert(0,'/workspace/p36-erdos827/research/p34'); sys.path.insert(0,'/workspace/p36-erdos827/research/p10')
from an34 import load, classes
def logR(P,tr):
    a=P[0]; x=P[tr[:,0]]; y=P[tr[:,1]]
    cr=np.abs(((x-a).conj()*(y-a)).imag)
    return np.log(np.abs(x-a)*np.abs(y-a)*np.abs(x-y)/(2*cr))
def run(f,ci,cj,seed=0,iters=15,nsteps=40):
    X=load(f); G=classes(X); G=[g for g in G]
    pairs=[]  # (triple, reference triple)
    for g in G:
        for _,i,j in g[1:]: pairs.append(((i,j),(g[0][1],g[0][2])))
    pairs.append(((G[ci][0][1],G[ci][0][2]),(G[cj][0][1],G[cj][0][2])))
    A=np.array([p[0] for p in pairs]); B=np.array([p[1] for p in pairs])
    v=np.r_[X.real,X.imag]; h=1e-7
    P0=X; gap0=(logR(P0,A)-logR(P0,B))[-1]
    for st in range(1,nsteps+1):
        tgt=np.zeros(len(A)); tgt[-1]=gap0*(1-st/nsteps)
        def F(v):
            P=v[:37]+1j*v[37:]; return logR(P,A)-logR(P,B)-tgt
        for it in range(iters):
            f0=F(v); res=np.abs(f0).max()
            if res<1e-13: break
            J=np.empty((len(f0),74))
            for c in range(74):
                e=np.zeros(74); e[c]=h; J[:,c]=(F(v+e)-F(v-e))/(2*h)
            dv=np.linalg.lstsq(J,-f0,rcond=1e-12)[0]
            step=1.0
            while step>1e-6 and np.abs(F(v+step*dv)).max()>res: step/=2
            v=v+step*dv
        if res>1e-8: break
    res=max(res,abs(gap0*(1-st/nsteps)))
    P=v[:37]+1j*v[37:]
    move=np.abs(P-X).max()/np.abs(X).max()
    # GP checks
    tri=np.array(list(itertools.combinations(range(37),3)))
    a,b,c=P[tri[:,0]],P[tri[:,1]],P[tri[:,2]]
    sinv=np.abs(((b-a).conj()*(c-a)).imag)/(np.abs(b-a)*np.abs(c-a))
    q=np.array(list(itertools.combinations(range(37),4)))
    z=[P[q[:,k]] for k in range(4)]
    cr=(z[0]-z[2])*(z[1]-z[3])/((z[0]-z[3])*(z[1]-z[2]))
    conc=np.abs(cr.imag)/np.abs(cr)
    Gn=classes(P,tol=1e-9); sizes=sorted([len(g) for g in Gn],reverse=True)[:5]
    return res,move,sinv.min(),conc.min(),sizes,P
if __name__=='__main__':
    f=sys.argv[1]; X=load(f); G=classes(X)
    order=sorted(range(len(G)),key=lambda i:-len(G[i]))
    big=order[0]; rb=np.log(G[big][0][0]); small=sorted([i for i in order if len(G[i])==4],key=lambda i:abs(np.log(G[i][0][0])-rb))[:int(sys.argv[2])]
    print(f.split('/')[-1],'big class size',len(G[big]))
    for s in small:
        res,move,gs,gc,sizes,P=run(f,big,s)
        print('  merge 4-class',s,'into big: final residual %.2e  max rel move %.2e  GP min sin %.2e  min concyc %.2e  top sizes'%(res,move,gs,gc),sizes)
        np.save('/workspace/p36-erdos827/research/p36/m36_%s_%d.npy'%(f.split('/')[-1][:-9],s),np.c_[P.real,P.imag])
