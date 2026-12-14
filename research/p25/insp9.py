import json,glob,numpy as np
from odd import coef, residual
f=[g for g in glob.glob('odd_9_*.json') if json.load(open(g))['good']][0]
d=json.load(open(f)); n=9; s=d['orders'][0]; C=coef(s,n)
for g in d['good'][:3]:
    th=np.array(g['th']); o=np.exp(1j*np.r_[0,th]); c=C@o
    print('o',np.round(o,4))
    print('c',np.round(c,4))
    # Jacobian nullity
    h=1e-7; J=np.array([(residual(th+h*e,[C],n)-residual(th-h*e,[C],n))/(2*h) for e in np.eye(n-1)]).T
    sv=np.linalg.svd(J,compute_uv=False); print('sv',np.round(sv,6))
    # relations: angles
    ang=np.angle(o); print('o_k*o_{k+?}', [ (k, np.round(np.angle(o[k]*o[(k+3)%n]/(o[(k+1)%n]*o[(k+2)%n])),4)) for k in range(n)])
