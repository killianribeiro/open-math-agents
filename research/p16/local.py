
import numpy as np, glob, itertools, sys
def R(a,b,c):
    A=abs(b-c);B=abs(a-c);C=abs(a-b)
    cr=abs(((b-a).conjugate()*(c-a)).imag)
    return A*B*C/(2*cr)
def local(X,tol=1e-8):
    n=len(X); out=[]
    for a in range(n):
        others=[i for i in range(n) if i!=a]
        prs=list(itertools.combinations(others,2))
        rs=np.array([R(X[a],X[b],X[c]) for b,c in prs])
        o=np.argsort(rs); cls=[]; cur=[o[0]]
        for i in o[1:]:
            if abs(rs[i]-rs[cur[-1]])<=tol*rs[i]: cur.append(i)
            else: cls.append(cur); cur=[i]
        cls.append(cur)
        EX=0;S=0;nd=0
        for c in cls:
            k=len(c)
            if k>12: EX+=k*(k-12); nd+=1
            deg={}
            for i in c:
                for v in prs[i]: deg[v]=deg.get(v,0)+1
            S+=sum(1 for v in deg.values() if v>=2)
        out.append((EX,S,nd,EX+21*S))
    return out
if __name__=="__main__":
 for f in sorted(glob.glob('/workspace/p16-erdos827/research/p10/*.npy')):
    X=np.load(f); L=local(X)
    S=sum(l[1] for l in L); print(f.split('/')[-1],'Sord',S,'maxL',max(l[3] for l in L),'maxS',max(l[1] for l in L),'sumEX',sum(l[0] for l in L),'dense',sum(l[2] for l in L)); sys.stdout.flush()
