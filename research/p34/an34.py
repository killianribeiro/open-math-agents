# P34: class-structure analysis at vertex a (row 0) of mp40 coordinate files
import numpy as np, sys, itertools
def load(f):
    P=np.loadtxt(f); return P[:,0]+1j*P[:,1]
def circR(a,x,y):
    cr=abs(((x-a).conjugate()*(y-a)).imag)
    return abs(x-a)*abs(y-a)*abs(x-y)/(2*cr)
def classes(X,tol=1e-12):
    a=X[0]; n=len(X); items=[]
    for i in range(1,n):
        for j in range(i+1,n): items.append((circR(a,X[i],X[j]),i,j))
    items.sort(); G=[[items[0]]]
    for it in items[1:]:
        if abs(it[0]-G[-1][-1][0])<=tol*it[0]: G[-1].append(it)
        else: G.append([it])
    return G
def comps(g):
    adj={}
    for _,i,j in g: adj.setdefault(i,[]).append(j); adj.setdefault(j,[]).append(i)
    seen=set(); out=[]
    for v in adj:
        if v in seen: continue
        st=[v]; c=[]; seen.add(v)
        while st:
            u=st.pop(); c.append(u)
            for w in adj[u]:
                if w not in seen: seen.add(w); st.append(w)
        e=sum(len(adj[u]) for u in c)//2
        out.append(('C' if e==len(c) else 'P', e))
    return out,adj
def rect_conic(pts):
    # fit A(x^2-y^2)+2Bxy+Dx+Ey+F=0 through pts (least squares null vector), return coeffs & residual
    M=np.array([[p.real**2-p.imag**2,2*p.real*p.imag,p.real,p.imag,1] for p in pts])
    u,s,vt=np.linalg.svd(M); return vt[-1], s
if __name__=='__main__':
    for f in sys.argv[1:]:
        X=load(f); G=classes(X)
        EX=0; D=0; big=[]
        for g in G:
            k=len(g); cs,adj=comps(g)
            D+=sum(1 for v in adj if len(adj[v])==2); EX+=k*max(0,k-12)
            if k>=5: big.append((k,sorted(cs)))
        print(f,'D',D,'EX',EX,'L',EX+21*D,'nclasses>=2',sum(1 for g in G if len(g)>=2))
        for k,cs in sorted(big,reverse=True)[:8]: print('  k',k,cs)
