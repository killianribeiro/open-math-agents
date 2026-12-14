
import numpy as np, sys, itertools
from lib import *
from build import gp_margin
def indep(Y,tol=1e-9):
    """independent check in original frame: X={0}U1/conj(Y); circumradius of every triple at a=0"""
    X=np.concatenate([[0],1/np.conj(Y)]); n=len(X)
    def R(a,b,c):
        A=abs(b-c);B=abs(a-c);C=abs(a-b); cr=abs(((b-a).conjugate()*(c-a)).imag); return A*B*C/(2*cr)
    pr=list(itertools.combinations(range(1,n),2))
    rs=np.array([R(X[0],X[b],X[c]) for b,c in pr])
    o=np.argsort(rs); cls=[]; cur=[o[0]]
    for i in o[1:]:
        if abs(rs[i]-rs[cur[-1]])<=tol*rs[i]: cur.append(i)
        else: cls.append(cur);cur=[i]
    cls.append(cur)
    EX=0;D=0;sizes=[]
    for c in cls:
        k=len(c)
        if k>12: EX+=k*(k-12)
        deg={}
        for i in c:
            for v in pr[i]: deg[v]=deg.get(v,0)+1
        D+=sum(1 for v in deg.values() if v>=2); sizes.append(k)
    srt=np.sort(rs); gaps=np.diff(srt)/srt[1:]
    return EX,D,max(sizes),gaps
if __name__=="__main__":
    Y=np.load(sys.argv[1])
    for tol in (1e-6,1e-9,1e-11,1e-12):
        print('tol',tol,'(L,EX,D)=',value(Y,tol,ret=True)[:3])
    EX,D,mx,gaps=indep(Y)
    print('independent (original frame, circumradii of triples at a): EX',EX,'D',D,'max class',mx,'L',EX+21*D)
    g=gaps[gaps>1e-9]; print('within-class relative spread <= 1e-9 enforced; min relative gap between distinct classes: %.3e'%g.min(), '  #distinct classes',(gaps>1e-9).sum()+1)
    print('GP margins (min |sin| collinear, min |Im crossratio|/|cr| concyclic) over 37 pts:',gp_margin(Y))
    # radial / a-distance info
    X=1/np.conj(Y); print('|x| range',abs(X).min(),abs(X).max())
