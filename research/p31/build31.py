
# Prover 31: in the poor-valid D322 set (P17 mid3409 = P26 Y_D322), move the symmetric pairs of the rich
# rectangular conic K1 (a + 11 pairs, centre-free 12) ALONG K1 (partners kept antipodal), so the 55
# parallelogram 4-cycle classes on K1 survive by the reflection identity, and merge several vertex-disjoint
# 4-cycles into ONE radius class.  Then check: class size, D, EX, gp margins, mcf (poor case iff <= 12).
import numpy as np, sys, itertools
sys.path.insert(0,'../p10'); sys.path.insert(0,'../p17')
import warnings; warnings.filterwarnings('ignore')
from lib import value
from t import mcf, gpvals
Y0=np.load('../p26/Y_D322.npy'); X0=np.concatenate([[0],1/np.conj(Y0)])
K1=list(range(0,24))
def fitconic(X,idx):
    R=np.c_[X.real,X.imag][idx]
    V=np.c_[R[:,0]**2-R[:,1]**2,2*R[:,0]*R[:,1],R[:,0],R[:,1],np.ones(len(idx))]
    c=np.linalg.svd(V)[2][-1]; res=np.abs(V@c).max()
    return c,res
c,res=fitconic(X0,[i for i in K1 if i!=14])
A,B,D,E,F=c
h=complex(-(A*D+B*E),A*E-B*D)/(2*(A*A+B*B))
w=A-1j*B
on=lambda z: (w*(z-h)**2)
Fp=on(0).real   # Re(w (z-h)^2) = Fp on K1
print('fit res',res,'centre',h,'pt14 on K1? |Re-Fp|=',abs(on(X0[14]).real-Fp))
pairs=[(1,12),(2,13),(3,15),(4,16),(5,17),(6,18),(7,19),(8,20),(9,21),(10,22),(11,23)]
for p,q in pairs: assert abs(X0[p]+X0[q]-2*h)<1e-6, (p,q)
s0=np.array([on(X0[p]).imag for p,q in pairs])
def point(s,ref):
    z=h+np.sqrt((Fp+1j*s)/w)
    return z if abs(z-ref)<abs(2*h-z-ref) else 2*h-z
def build(s):
    X=X0.copy()
    for k,(p,q) in enumerate(pairs):
        z=point(s[k],X0[p]); X[p]=z; X[q]=2*h-z
    return X
def R(X,i,j):
    a=X[0];b=X[i];cc=X[j]
    A_=abs(b-cc);B_=abs(a-cc);C_=abs(a-b); ar=abs(((b-a).conjugate()*(cc-a)).imag)/2
    return A_*B_*C_/(4*ar)
def solve(groups,free,seed=0,iters=60):
    # groups: list of pair-index pairs (i,j) meaning 4-cycle C_ij; all to share one radius
    s=s0.copy(); rng=np.random.default_rng(seed)
    def F_(s):
        X=build(s); r=[R(X,pairs[i][0],pairs[j][0]) for i,j in groups]
        return np.log(np.array(r[1:]))-np.log(r[0])
    for it in range(iters):
        f=F_(s)
        if np.abs(f).max()<1e-14: break
        Jm=np.zeros((len(f),len(free)))
        for m,k in enumerate(free):
            ds=np.zeros_like(s); ds[k]=1e-7*max(1,abs(s[k])); Jm[:,m]=(F_(s+ds)-f)/ds[k]
        step=np.linalg.lstsq(Jm,-f,rcond=None)[0]
        lam=1.0
        while lam>1e-4:
            s2=s.copy(); s2[free]+=lam*step
            if np.abs(F_(s2)).max()<np.abs(f).max(): s=s2; break
            lam/=2
        else: break
    return s,np.abs(F_(s)).max()
if __name__=='__main__':
    ng=int(sys.argv[1]) if len(sys.argv)>1 else 4
    groups=[(2,3),(4,5),(6,7),(8,9)][:ng]
    free=[2,3,4,5,6,7,8,9,10]
    s,err=solve(groups,free)
    X=build(s); Y=1/np.conj(X[1:])
    L,EX,D,det=value(Y,1e-9,ret=True)
    g=gpvals(X)
    print('groups',groups,'resid',err,'L,EX,D',L,EX,D,'top classes',sorted([k for k,d in det],reverse=True)[:6],'gp',g[:2])
    b,con=mcf(X); print('mcf',b,'top conics',con[:4])
    np.save('p31_merge%d.npy'%ng,Y)
