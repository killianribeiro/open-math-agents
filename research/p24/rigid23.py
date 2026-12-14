# P24: are P23's two-36-cycle gp configurations rigid?  (nullity of the class-equality Jacobian; 2 = rotation+scale only)
import numpy as np, sys, glob, json
sys.path.insert(0,'../p17'); sys.path.append('../p10')
from lib import rho_pairs, classes, value, jac_rho
from build import gp_margin
from t import mcf
n=36
for f in sorted(glob.glob('../p23/sl_36_*.npy'))+sys.argv[1:]:
    p=np.load(f)
    if p.dtype==complex: Y=p
    else:
        t=np.r_[0.0,p[:n-1]]; O=np.exp(1j*t); Y=1/np.conj(O+np.roll(O,-1))  # P23 stores original-frame points (a=0): invert
    I,J,rho=rho_pairs(Y); L=value(Y,1e-9,ret=True)
    cl=[c for c in classes(rho,1e-9) if len(c)>=2]
    Jm=jac_rho(Y,I,J); R=np.array([(Jm[e]-Jm[c[0]])/rho[c[0]] for c in cl for e in c[1:]])
    s=np.linalg.svd(R,compute_uv=False); rk=(s>1e-8*s[0]).sum()
    X=np.concatenate([[0],1/np.conj(Y)])
    print(f,'L,EX,D',L[:3],'classes',sorted([len(c) for c in cl],reverse=True)[:4],'eqs',len(R),'rank',rk,'nullity',72-rk,'gp',gp_margin(Y),'mcf',mcf(X)[0],'sv tail',s[-3:],flush=True)
