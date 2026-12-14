# P24: 40-digit verification. Classes read off in double (tol 1e-9), solution REFINED by mp Newton (min-norm) on all class
# equalities to ~1e-35, then: class sizes/L recomputed in mp from circumradii in the ORIGINAL frame, min gap between distinct
# classes, and general position of {a} U X over all triples and quadruples, in mp.
import numpy as np, sys, itertools, mpmath as mp
sys.path.insert(0,'../p17')
from lib import rho_pairs, classes, value
mp.mp.dps=40
def rho_mp(Y,i,j):
    p=Y[i];q=Y[j]
    return abs((mp.conj(p)*q).imag)/abs(p-q)
def refine(Y,cls,I,J,its=8):
    Y=[mp.mpc(complex(z).real,complex(z).imag) for z in Y]
    n=len(Y)
    # choose a maximal independent subset of the equalities (the sets have many dependent = 'free' equalities)
    from build import eqs_res_jac
    import scipy.linalg as sl
    _,Rd=eqs_res_jac(np.array([complex(z) for z in Y]),cls,I,J,None)
    q,rr,piv=sl.qr(Rd.T,pivoting=True,mode='economic')
    dg=np.abs(np.diag(rr)); rk=int((dg>1e-9*dg[0]).sum()); sel=set(int(v) for v in piv[:rk])
    print('  independent equalities',rk,'of',len(Rd),flush=True)
    for it in range(its):
        res=[];rows=[]
        h=mp.mpf(10)**-25
        rh={}
        def r(e): return rho_mp(Y,I[e],J[e])
        for c in cls:
            r0=r(c[0])
            for e in c[1:]: res.append(r(e)/r0-1)
        mx=max(abs(x) for x in res) if res else 0
        if mx<mp.mpf(10)**-36: break
        # Jacobian by complex-step-free central differences at high precision
        A=mp.matrix(len(res),2*n)
        for k in range(n):
            for comp in (0,1):
                d=h if comp==0 else 1j*h
                Yp=list(Y);Yp[k]=Y[k]+d
                Ym=list(Y);Ym[k]=Y[k]-d
                row=0
                for c in cls:
                    if k not in [I[e] for e in c]+[J[e] for e in c]:
                        row+=len(c)-1;continue
                    p0=rho_mp(Yp,I[c[0]],J[c[0]]);m0=rho_mp(Ym,I[c[0]],J[c[0]])
                    for e in c[1:]:
                        A[row,2*k+comp]=(rho_mp(Yp,I[e],J[e])/p0-rho_mp(Ym,I[e],J[e])/m0)/(2*h); row+=1
        keep=sorted(sel)
        A2=mp.matrix(len(keep),2*n)
        for a_,ri in enumerate(keep):
            for cc in range(2*n): A2[a_,cc]=A[ri,cc]
        A=A2; rv=mp.matrix([res[ri] for ri in keep])
        M=A*A.T
        lam=mp.lu_solve(M,-rv)
        dx=A.T*lam
        Y=[Y[k]+dx[2*k]+1j*dx[2*k+1] for k in range(n)]
        print('  mp newton it',it,'max res',mp.nstr(mx,3),flush=True)
    return Y,mx
def check(path):
    Yd=np.load(path)
    I,J,rho=rho_pairs(Yd)
    cl=[list(map(int,c)) for c in classes(rho,1e-9) if len(c)>=2]
    print(path,'double value',value(Yd,1e-9,ret=True)[:3],' #nontrivial classes',len(cl),flush=True)
    Y,mx=refine(Yd,cl,I,J)
    n=len(Y)
    X=[mp.mpc(0)]+[1/mp.conj(z) for z in Y]
    def R(a,b,c):
        A_=abs(b-c);B=abs(a-c);C=abs(a-b); cr=abs((mp.conj(b-a)*(c-a)).imag); return A_*B*C/(2*cr)
    pr=list(itertools.combinations(range(1,n+1),2))
    rs=[R(X[0],X[b],X[c]) for b,c in pr]
    o=sorted(range(len(rs)),key=lambda i:rs[i])
    groups=[[o[0]]]; gaps=[]
    for i in o[1:]:
        g=abs(rs[i]-rs[groups[-1][-1]])/rs[i]
        if g<mp.mpf(10)**-30: groups[-1].append(i)
        else: groups.append([i]); gaps.append(g)
    EX=0;D=0;sizes=[]
    for g in groups:
        k=len(g); sizes.append(k)
        if k>12: EX+=k*(k-12)
        deg={}
        for i in g:
            for v in pr[i]: deg[v]=deg.get(v,0)+1
        D+=sum(1 for v in deg.values() if v>=2)
    print('  mp(40): classes equal to 1e-30 in original frame: L=%d EX=%d D=%d  sizes>=13: %s  min rel gap between distinct classes %s'%(EX+21*D,EX,D,sorted([s for s in sizes if s>=13],reverse=True),mp.nstr(min(gaps),3)),flush=True)
    N=len(X); colmin=mp.inf
    for a,b,c in itertools.combinations(range(N),3):
        v=abs((mp.conj(X[b]-X[a])*(X[c]-X[a])).imag)/(abs(X[b]-X[a])*abs(X[c]-X[a]))
        if v<colmin: colmin=v
    ccmin=mp.inf
    for a,b,c,d in itertools.combinations(range(N),4):
        cr=(X[a]-X[c])*(X[b]-X[d])/((X[a]-X[d])*(X[b]-X[c]))
        v=abs(cr.imag)/abs(cr)
        if v<ccmin: ccmin=v
    print('  mp(40) general position: min normalised |sin| over triples %s, min |Im cr|/|cr| over quadruples %s'%(mp.nstr(colmin,4),mp.nstr(ccmin,4)),flush=True)
    return Y
if __name__=='__main__':
    for f in sys.argv[1:]:
        Y=check(f)
        with open(f.replace('.npy','_mp40.txt'),'w') as fh:
            fh.write('# a=0 (original frame); X_k = 1/conj(Y_k), 40 digits; Y refined\n')
            for z in Y:
                x=1/mp.conj(z); fh.write('%s %s\n'%(mp.nstr(x.real,40),mp.nstr(x.imag,40)))
