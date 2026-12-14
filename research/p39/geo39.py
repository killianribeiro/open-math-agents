# P39 numerics: GP margins, diagonal points, conic parametrisation of cycles in one class, partner-product law
import numpy as np, sys, itertools
sys.path.insert(0,'/workspace/p39-erdos827/research/p34'); sys.path.insert(0,'/workspace/p39-erdos827/research/p39')
from an34 import load, classes
import importlib.util
spec=importlib.util.spec_from_file_location('c39','/workspace/p39-erdos827/research/p39/cyc39.py')
def cycles4(g):
    adj={}
    for _,i,j in g: adj.setdefault(i,set()).add(j); adj.setdefault(j,set()).add(i)
    res=set()
    for v in adj:
        for w in adj[v]:
            for z in adj[v]:
                if z<=w: continue
                for u in (adj[w]&adj[z])-{v}:
                    c=tuple(sorted([v,w,u,z]))
                    res.add((c,(v,w,u,z)))
    d={}
    for c,o in res: d.setdefault(c,o)
    return list(d.values())
def centres(a,r,x):
    m=(a+x)/2; d=abs(x-a)/2; h=np.sqrt(max(r*r-d*d,0)); n=1j*(x-a)/abs(x-a)
    return m+h*n, m-h*n
def common_centre(a,r,x,y):
    cx=centres(a,r,x); cy=centres(a,r,y)
    best=min(((abs(p-q),p) for p in cx for q in cy),key=lambda t:t[0]); return best[1]
f=sys.argv[1]; X=load(f); a=X[0]; n=len(X); G=classes(X)
# GP margins
Z=X-a
def concyc(p,q,s,t):
    M=np.array([[z.real,z.imag,abs(z)**2,1] for z in (p,q,s,t)]); return abs(np.linalg.det(M))/max(1,np.max(np.abs(M))**3)
mc=min(concyc(*[X[i] for i in c]) for c in itertools.combinations(range(n),4))
ml=min(abs(((X[j]-X[i]).conjugate()*(X[k]-X[i])).imag) for i,j,k in itertools.combinations(range(n),3))
print(f.split('/')[-1],'min concyclic det %.2e'%mc,'min collinear %.2e'%ml)
key=lambda z:(round(z.real,8),round(z.imag,8)); Xs={key(z) for z in X}
nd=0; ndin=0; partner_checks=[]
for g in G:
    if len(g)<13: continue
    r=g[0][0]; cy=cycles4(g)
    for (v,w,u,z) in cy:
        os_=[common_centre(a,r,X[p],X[q]) for p,q in ((z,v),(v,w),(w,u),(u,z))]  # o_v between edges
        # side sums should be the X points
        d1=os_[0]+os_[2]-a; d2=os_[1]+os_[3]-a; nd+=2
        ndin+= (key(d1) in Xs)+(key(d2) in Xs)
print(' diagonal points o1+o3, o2+o4 checked',nd,'in X:',ndin)
