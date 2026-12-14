"""POOR-CASE version (accept only if mcf <= 12, P10's t.mcf). Conditional test of (A): can a vertex with D_a >= 250 have THREE classes of size >= 19?
Start: P24 mb_cont_7 (classes 24,16,16 at D=322). Grow the two 16-classes by merging other classes / single edges
(degree <= 2), optionally dropping a random set of small-class constraints to free dof, keeping gp and D >= DMIN."""
import sys, numpy as np, time
sys.path.insert(0,'../p17')
from lib import *
from build import polish, gp_margin, class_stats, start_classes
sys.path.insert(0,'../p10')
import warnings; warnings.filterwarnings('ignore')
from t import mcf
def poor(Z): return mcf(np.concatenate([[0],1/np.conj(Z)]))[0]<=12
SINGLE=int(sys.argv[10]) if len(sys.argv)>10 else 0
Y=np.load(sys.argv[1]); seed=int(sys.argv[2]); ndrop=int(sys.argv[3]); DMIN=int(sys.argv[4]); gthr=float(sys.argv[5]); tmax=float(sys.argv[6])
rng=np.random.default_rng(seed); TRY=int(sys.argv[7]) if len(sys.argv)>7 else 60
I,J,_=rho_pairs(Y)
cE=[list(map(int,c)) for c in start_classes(Y)]
cE.sort(key=len,reverse=True)
L=value(Y,1e-9,ret=True); print('start L',L[0],'EX',L[1],'D',L[2],'sizes',[len(c) for c in cE[:6]],flush=True)
NT=int(sys.argv[8]) if len(sys.argv)>8 else 2
rng.shuffle(cE)
cE.sort(key=len,reverse=True)
targets=[c for c in cE[0:NT]]; fixed=[]; others=cE[NT:]
# drop small constraints
rng.shuffle(others); dropped=others[:ndrop]; others=others[ndrop:]
t0=time.time(); fails=set()
def big3(Z):
    L=value(Z,1e-9,ret=True); return L, sorted([k for k,d in L[3]],reverse=True)[:4]
while time.time()-t0<tmax and min(len(t) for t in targets)<19:
    ti=int(np.argmin([len(t) for t in targets])); T=targets[ti]
    rho=rho_pairs(Y)[2]; r0=rho[T[0]]
    inO={e:k for k,c in enumerate(others) for e in c}
    inT=set(e for t in targets+fixed for e in t)
    order=np.argsort(np.abs(rho-r0)/r0); done=False; tried=0
    for e in order[:600]:
        e=int(e)
        if e in inT: continue
        grp=others[inO[e]] if e in inO else [e]
        if SINGLE and len(grp)>1: continue
        key=(ti,len(T),tuple(sorted(grp)))
        if key in fails: continue
        M=T+grp
        if class_stats(M,I,J)[2]>2: continue
        tried+=1
        if tried>TRY: break
        newO=[c for c in others if c is not grp]
        newT=[M if k==ti else t for k,t in enumerate(targets)]
        Z,r=polish(Y,fixed+newT+newO,I,J,iters=40)
        if r<1e-12 and np.abs(Z).max()<50:
            g=min(gp_margin(Z))
            if g>gthr:
                Lz,top=big3(Z)
                if Lz[2]>=DMIN and poor(Z):
                    Y=Z; targets=newT; others=newO; done=True
                    print('merge',len(grp),'-> sizes',[len(t) for t in fixed+targets],'actual top',top,'L',Lz[0],'D',Lz[2],'gp',g,'t',round(time.time()-t0),flush=True)
                    break
        fails.add(key)
    if not done: print('stuck',[len(t) for t in targets]); break
np.save('%s_s%d_d%d.npy'%(sys.argv[9] if len(sys.argv)>9 else 'third',seed,ndrop),Y)
Lz,top=big3(Y); print('final top',top,'L',Lz[0],'EX',Lz[1],'D',Lz[2],'gp',gp_margin(Y),flush=True)
