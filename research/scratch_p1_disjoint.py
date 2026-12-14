
import numpy as np, itertools, math
def cr(u,v): return u[0]*v[1]-u[1]*v[0]
rng=np.random.default_rng(1)
def path(rho, n_lines, rng):
    th=np.sort(rng.uniform(0,1,n_lines))*1.6*math.pi + rng.uniform(0,2*math.pi)
    # gaps < pi automatically since total 1.6pi... ensure
    V=[]
    for i in range(n_lines-1):
        a1,a2=th[i],th[i+1]
        A=np.array([[math.cos(a1),math.sin(a1)],[math.cos(a2),math.sin(a2)]])
        V.append(np.linalg.solve(A,[rho,rho]))
    return V
r,s=1.0,1.7
best=None
for trial in range(200):
    Vr=path(1/(2*r),15,rng); Vs=path(1/(2*s),15,rng)
    pts=[np.zeros(2)]+[v/(v@v) for v in Vr+Vs]+list(rng.normal(0,1.5,(8,2)))
    P=np.array(pts)
    if np.abs(P).max()>50: continue
    # general position
    n=len(P); ok=True; mincol=1e9
    for i,j,k in itertools.combinations(range(n),3):
        d=abs(cr(P[j]-P[i],P[k]-P[i])); mincol=min(mincol,d)
    mincyc=1e9
    L=np.c_[P[:,0]**2+P[:,1]**2,P,np.ones(n)]
    for q in itertools.combinations(range(n),4):
        mincyc=min(mincyc,abs(np.linalg.det(L[list(q)])))
    best=(P,mincol,mincyc); break
P,mincol,mincyc=best
print("n",len(P),"min|collinear det|",mincol,"min|concyclic det|",mincyc)
def R(a,b,c):
    A=np.linalg.norm(b-c);B=np.linalg.norm(a-c);C=np.linalg.norm(a-b)
    ar=abs(cr(b-a,c-a))/2
    return A*B*C/(4*ar)
from collections import Counter
cnt=Counter()
for i,j in itertools.combinations(range(1,len(P)),2):
    cnt[round(R(P[0],P[i],P[j]),7)]+=1
print("top radius classes at a:",cnt.most_common(3))
# rectangular conic richness: conic A(x^2-y^2)+2Bxy+Dx+Ey+F
M=np.c_[P[:,0]**2-P[:,1]**2,2*P[:,0]*P[:,1],P[:,0],P[:,1],np.ones(len(P))]
mx=0
for q in itertools.combinations(range(len(P)),4):
    u,sv,vt=np.linalg.svd(M[list(q)]); c=vt[-1]
    vals=np.abs(M@c)/np.linalg.norm(M,axis=1)
    k=(vals<1e-9).sum(); mx=max(mx,k)
print("max points on one rectangular conic:",mx)


