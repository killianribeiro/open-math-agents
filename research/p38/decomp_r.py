import sys, itertools, numpy as np
from collections import Counter, defaultdict
def load(f):
    P=np.load(f)
    if np.iscomplexobj(P): return P
    return P[:,0]+1j*P[:,1]
def analyse(z,tol=1e-9):
    n=len(z); mids=defaultdict(list)
    for x,y in itertools.combinations(range(n),2):
        s=z[x]+z[y]; mids[(round(s.real,7),round(s.imag,7))].append((x,y))
    rof={}
    for k,v in mids.items():
        for Z in v: rof[Z]=len(v)
    byr=Counter(); byk=Counter(); M=0; nz=0; conics=Counter()
    for (x,y),r in rof.items():
        others=[i for i in range(n) if i not in (x,y)]
        w=(z[others]-z[x])*(z[others]-z[y]); w=w/np.abs(w)
        G=np.abs((w[:,None]*np.conj(w[None,:])).imag)<tol
        seen=set(); f=0
        for i in range(len(others)):
            if i in seen: continue
            cl=set(np.nonzero(G[i])[0])|{i}; seen|=cl; k=len(cl)
            if k>=2:
                c=k*(k-1)//2; f+=c; byk[k]+=c; 
        byr[r]+=f; M+=f; nz+= f>0
    return M,dict(sorted(byr.items())),dict(sorted(byk.items())),nz,Counter(len(v) for v in mids.values())
for f in sys.argv[1:]:
    z=load(f); M,byr,byk,nz,rh=analyse(z)
    print(f.split('/')[-1],'M=',M,'#Z(N>0)=',nz,'\n  M by r_mid:',byr,'\n  M by class size k:',byk,'\n  centres with r>=2:',{k:v for k,v in sorted(rh.items()) if k>=2})
