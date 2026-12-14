"""Per-vertex radius-class profiles of the numerical configurations of provers 17 (results/*.json).
For each vertex a: classes = triples {a,y,z} with equal circumradius (rel tol 1e-9); class graph on X\{a}.
Reports L=EX+21D, D, S=2D, #classes k>=13, harmful excess H = sum_c (k(k-12)^+ - 21 P_c)^+, and tests
tempting claims."""
import json,glob,itertools,numpy as np
def circR(p,q,r):
    a=abs(q-r);b=abs(p-r);c=abs(p-q)
    ar=abs(((q-p).conjugate()*(r-p)).imag)/2
    return a*b*c/(4*ar)
def profile(X,ai,tol=1e-9):
    a=X[ai]; others=[i for i in range(len(X)) if i!=ai]
    prs=list(itertools.combinations(others,2))
    R=np.array([circR(a,X[i],X[j]) for i,j in prs])
    o=np.argsort(R); cls=[]; cur=[o[0]]
    for t in o[1:]:
        if abs(R[t]-R[cur[-1]])<=tol*R[t]: cur.append(t)
        else: cls.append(cur); cur=[t]
    cls.append(cur)
    out=[]
    for c in cls:
        deg={}
        for t in c:
            for v in prs[t]: deg[v]=deg.get(v,0)+1
        k=len(c); d=sum(1 for v in deg.values() if v==2); P=k-d
        ncomp=len(deg)-k+0  # components = vertices - edges for forests; cycles add 1 each
        cyc=(len(deg)-k)  # = P (paths) ; cycles = comps - P computed below
        out.append((k,d,P))
    return out
res=[]
for f in sorted(glob.glob('../p17/results/*.json')):
    J=json.load(open(f)); X=np.array([complex(float(x),float(y)) for x,y in J['X']])
    best=None
    for ai in range(len(X)):
        pr=profile(X,ai)
        EX=sum(k*max(k-12,0) for k,d,P in pr); D=sum(d for k,d,P in pr)
        H=sum(max(0,k*max(k-12,0)-21*P) for k,d,P in pr)
        big=sorted([(k,d) for k,d,P in pr if k>=13],reverse=True)
        row=dict(f=f.split('/')[-1],a=ai,L=EX+21*D,EX=EX,D=D,H=H,big=big,maxk=max(k for k,_,_ in pr),
                 ncls=len(pr), sumk=sum(k for k,_,_ in pr))
        res.append(row)
        if best is None or row['L']>best['L']: best=row
    Ds=[r['D'] for r in res if r['f']==best['f']]
    print(best['f'],'maxL',best['L'],'EX',best['EX'],'D',best['D'],'H',best['H'],'big',best['big'][:6],'maxk',best['maxk'],
          '| #vertices D>=249:',sum(1 for x in Ds if x>=249),'maxD',max(Ds))
json.dump(res,open('vertex_profiles.json','w'))
