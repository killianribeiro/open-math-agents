
import sys; sys.path.insert(0,'/workspace/p10-erdos827/research/p10'); sys.path.insert(0,'/workspace/p5/scratch')
from t import *
import random, cmath, mpmath as mp, itertools, json
mp.mp.dps=60
def cs3450(mpmode=False):
    random.seed(1)
    Pt=complex(0.3,0.7); d1=cmath.exp(1j*0.4); d2=cmath.exp(1j*1.9)
    U=[Pt]+[Pt+d1*random.uniform(0.5,6)*(random.choice([-1,1])) for _ in range(11)]+[Pt+d2*random.uniform(0.5,6)*random.choice([-1,1]) for _ in range(6)]
    extra=Pt+d2*2.345
    if not mpmode:
        X=[]
        for u in U: w=cmath.sqrt(u); X+=[w,-w]
        X.append(cmath.sqrt(extra)); return np.array(X)
    # exact-ish rebuild: lines through mp Pt with mp directions, so collinearity in u-plane is exact to 60 digits
    random.seed(1); P=mp.mpc(0.3,0.7); D1=mp.expjpi(mp.mpf(0.4)/mp.pi); D2=mp.expjpi(mp.mpf(1.9)/mp.pi)
    U=[P]+[P+D1*mp.mpf(random.uniform(0.5,6))*random.choice([-1,1]) for _ in range(11)]+[P+D2*mp.mpf(random.uniform(0.5,6))*random.choice([-1,1]) for _ in range(6)]
    X=[]
    for u in U: w=mp.sqrt(u); X+=[w,-w]
    X.append(mp.sqrt(P+D2*mp.mpf(2.345))); return X
def mp_checks(X):
    n=len(X)
    col=min(abs(mp.im(mp.conj(X[j]-X[i])*(X[k]-X[i])))/(abs(X[j]-X[i])*abs(X[k]-X[i])) for i,j,k in itertools.combinations(range(n),3))
    cyc=mp.inf
    for a,b,c,d in itertools.combinations(range(n),4):
        cr=(X[a]-X[c])*(X[b]-X[d])/((X[a]-X[d])*(X[b]-X[c])); v=abs(mp.im(cr))/abs(cr)
        if v<cyc: cyc=v
    # M by brute force circumradii in mp: R^2 = |ab|^2|bc|^2|ca|^2/(4 cross^2); count equal (rel<1e-40) and record smallest nonzero gap
    def R2(a,b,c):
        cr=mp.im(mp.conj(b-a)*(c-a)); return abs(a-b)**2*abs(b-c)**2*abs(c-a)**2/(4*cr**2)
    M=0; gap=mp.inf; eqmax=mp.mpf(0)
    for i,j in itertools.combinations(range(n),2):
        rs=sorted(R2(X[i],X[j],X[k]) for k in range(n) if k!=i and k!=j)
        for s in range(len(rs)-1):
            rel=(rs[s+1]-rs[s])/rs[s+1]
            if rel<mp.mpf(10)**-40: M+=1; eqmax=max(eqmax,rel)
            else: gap=min(gap,rel)
    return col,cyc,M,eqmax,gap
if __name__=="__main__":
    Xm=cs3450(True)
    col,cyc,M,eqmax,gap=mp_checks(Xm)
    print("cs3450 mp60: min col %s  min cyc %s  bruteM(mp, adjacent-equal count) %d  max rel diff among equal %s  min rel gap among unequal %s"%(mp.nstr(col,5),mp.nstr(cyc,5),M,mp.nstr(eqmax,3),mp.nstr(gap,5)))
    Xf=np.array([complex(z) for z in Xm]); np.save("cs3450.npy",Xf)
    print("float: fastM",fastM(Xf),"bruteM",bruteM(Xf),"mcf",mcf(Xf)[0])
