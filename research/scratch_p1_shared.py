
import numpy as np, itertools, math

class _R: pass
def least_squares(f,x0,**kw):
    x=np.array(x0,float)
    for it in range(200):
        F=np.array(f(x)); 
        J=np.zeros((len(F),len(x))); h=1e-8
        for k in range(len(x)):
            e=np.zeros(len(x)); e[k]=h; J[:,k]=(np.array(f(x+e))-np.array(f(x-e)))/(2*h)
        dx=np.linalg.lstsq(J,-F,rcond=None)[0]
        x=x+dx
        if np.linalg.norm(dx)<1e-15: break
    r=_R(); r.x=x; r.cost=0.5*float(np.sum(np.array(f(x))**2)); return r

def cr(u,v): return u[0]*v[1]-u[1]*v[0]
rho_r=0.5
def verts(th):
    V=[]
    for i in range(len(th)-1):
        a1,a2=th[i],th[i+1]
        A=np.array([[math.cos(a1),math.sin(a1)],[math.cos(a2),math.sin(a2)]])
        V.append(np.linalg.solve(A,[rho_r,rho_r]))
    return V
pairs=[(i,i+2) for i in range(12)]+[(0,13)]  # 13 s-edges on same 14 vertices
def res(x):
    th=x[:15]; rs=x[15]; V=verts(th)
    out=[]
    for i,j in pairs:
        p,q=V[i],V[j]; d=abs(cr(p,q))/np.linalg.norm(p-q)
        out.append(d-rs)
    return out
rng=np.random.default_rng(3); sol=None
for t in range(150):
    th0=np.sort(rng.uniform(0,1.7*math.pi,15)); x0=np.r_[th0,rng.uniform(0.1,0.4)]
    try: r=least_squares(res,x0,xtol=1e-15,ftol=1e-15,gtol=1e-15)
    except Exception: continue
    if r.cost<1e-26 and r.x[15]>0.02 and abs(r.x[15]-rho_r)>0.02:
        th=r.x[:15]
        if np.all(np.diff(th)>0.02) and th[-1]-th[0]<2*math.pi-0.05:
            sol=r.x; break
print("found",sol is not None)
if sol is not None:
    V=verts(sol[:15]); P=np.array([np.zeros(2)]+[v/(v@v) for v in V])
    rng2=np.random.default_rng(5); P=np.r_[P,rng2.normal(0,1,(22,2))]
    n=len(P); mincol=min(abs(cr(P[j]-P[i],P[k]-P[i])) for i,j,k in itertools.combinations(range(n),3))
    L=np.c_[P[:,0]**2+P[:,1]**2,P,np.ones(n)]
    mincyc=min(abs(np.linalg.det(L[list(q)])) for q in itertools.combinations(range(n),4))
    def R(a,b,c):
        return np.linalg.norm(b-c)*np.linalg.norm(a-c)*np.linalg.norm(a-b)/(2*abs(cr(b-a,c-a)))
    from collections import Counter
    cnt=Counter(round(R(P[0],P[i],P[j]),6) for i,j in itertools.combinations(range(1,n),2))
    print("rho_s",sol[15],"r",1/(2*rho_r),"s",1/(2*sol[15]),"scale",np.abs(P).max())
    print("gp",mincol,mincyc,"classes",cnt.most_common(3))
    M=np.c_[P[:,0]**2-P[:,1]**2,2*P[:,0]*P[:,1],P[:,0],P[:,1],np.ones(n)]
    sub=list(range(15)); mx=0
    for q in itertools.combinations(range(n),4):
        u,sv,vt=np.linalg.svd(M[list(q)]); c=vt[-1]
        k=((np.abs(M@c)/np.linalg.norm(M,axis=1))<1e-8).sum(); mx=max(mx,k)
    print("max on rect conic",mx)

