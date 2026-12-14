
import sys, itertools, random, json, re
from fractions import Fraction
def load(path):
    txt=open(path).read().split('\n',1)[1]
    return [tuple(map(int,t.split(','))) for t in re.findall(r'\(([-\d,]+)\)',txt)]
def project(P, seed=7):
    random.seed(seed); d=len(P[0])
    M=[[random.randint(-10**6,10**6) for _ in range(d)] for _ in range(2)]
    return [(sum(M[0][i]*p[i] for i in range(d)), sum(M[1][i]*p[i] for i in range(d))) for p in P]
def check(Q):
    n=len(Q); assert len(set(Q))==n
    col=0
    for a,b,c in itertools.combinations(Q,3):
        if (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])==0: col+=1
    conc=0; par=0
    def cdet(p,q,r,s):
        rows=[(x-s[0],y-s[1],(x-s[0])**2+(y-s[1])**2) for (x,y) in (p,q,r)]
        (a1,b1,c1),(a2,b2,c2),(a3,b3,c3)=rows
        return a1*(b2*c3-b3*c2)-b1*(a2*c3-a3*c2)+c1*(a2*b3-a3*b2)
    for p,q,r,s in itertools.combinations(Q,4):
        if cdet(p,q,r,s)==0: conc+=1
        add=lambda u,v:(u[0]+v[0],u[1]+v[1])
        if add(p,q)==add(r,s) or add(p,r)==add(q,s) or add(p,s)==add(q,r): par+=1
    return col,conc,par
P=load(sys.argv[1]); Q=project(P, int(sys.argv[2]) if len(sys.argv)>2 else 7)
col,conc,par=check(Q)
from collections import Counter
sums=Counter(); 
for a,b in itertools.combinations(Q,2): sums[(a[0]+b[0],a[1]+b[1])]+=1
diffs=Counter()
for a,b in itertools.combinations(Q,2):
    v=(a[0]-b[0],a[1]-b[1]); 
    if v<(0,0): v=(-v[0],-v[1])
    diffs[v]+=1
print(json.dumps({"n":len(Q),"collinear_triples":col,"concyclic_4sets":conc,"parallelograms":par,
  "sum_formula":sum(m*(m-1)//2 for m in sums.values()),
  "top_r":sorted(sums.values(),reverse=True)[:8],"top_t":sorted(diffs.values(),reverse=True)[:10]}))
json.dump({"lattice_points":P,"planar_points":Q}, open(sys.argv[1].replace('.txt','_planar.json'),'w'))
