import numpy as np, itertools, random, cmath, math
def Mcount(P, tol=1e-9):
    P=np.asarray(P,dtype=complex); n=len(P); M=0
    for i,j in itertools.combinations(range(n),2):
        x,y=P[i],P[j]
        idx=[k for k in range(n) if k!=i and k!=j]
        phi=(P[idx]-x)*(P[idx]-y)
        ang=np.angle(phi)%np.pi
        # count pairs with equal angle mod pi
        a=np.sort(ang); 
        # group
        groups=[]; cur=1
        for t in range(1,len(a)):
            if abs(a[t]-a[t-1])<tol or (np.pi-a[t]+a[0]<tol and t==len(a)-1 and False): cur+=1
            else: groups.append(cur); cur=1
        groups.append(cur)
        # wraparound
        if len(groups)>1 and (a[0]+np.pi-a[-1])<tol: groups[0]+=groups.pop()
        M+=sum(g*(g-1)//2 for g in groups)
    return M
def gp(P,tol=1e-9):
    P=np.asarray(P,dtype=complex); n=len(P); bad=0
    for i,j,k in itertools.combinations(range(n),3):
        a,b,c=P[i],P[j],P[k]
        cr=((b-a).conjugate()*(c-a)).imag
        if abs(cr)<tol*abs(b-a)*abs(c-a): return False
    # concyclic: cross ratio real
    for q in itertools.combinations(range(n),4):
        a,b,c,d=P[list(q)]
        cr=(a-c)*(b-d)/((a-d)*(b-c))
        if abs(cr.imag)<tol*abs(cr): return False
    return True
