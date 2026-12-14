
import numpy as np, sys, math
sys.path.insert(0,'.')
from mtools import *
rng=np.random.default_rng(int(sys.argv[1]))
ts=rng.uniform(0.3,3,12)
H1=[np.array([t,1/t]) for t in ts]
S=H1+[-p for p in H1]
idx=[0,2,4] if sys.argv[2]=='a' else [0,2,13]
Q=np.array([S[i] for i in idx])
extra=rng.uniform(-2,2,2); Q4=np.vstack([Q,extra]); V=np.c_[Q4[:,0]**2-Q4[:,1]**2, 2*Q4[:,0]*Q4[:,1], Q4[:,0], Q4[:,1], np.ones(4)]
Aa,Bb,D,E,F=np.linalg.svd(V)[2][-1]
cen=np.array([-(Aa*D+Bb*E),Aa*E-Bb*D])/(2*(Aa*Aa+Bb*Bb))
# reflections of the 4 points through cen (on H3), plus 2 more new pairs on H3
new=[2*cen-q for q in Q]
# sample points on H3: solve for y given x
def onH3(x):
    # A(x^2-y^2)+2Bxy+Dx+Ey+F=0 -> -A y^2 + (2Bx+E) y + (A x^2 + D x + F)=0
    a=-Aa; b=2*Bb*x+E; c=Aa*x*x+D*x+F
    disc=b*b-4*a*c
    if disc<0: return None
    return np.array([x,(-b+math.sqrt(disc))/(2*a)])
k=0
while k<int(sys.argv[3]):
    p=onH3(cen[0]+rng.uniform(-3,3))
    if p is None: continue
    new+= [p,2*cen-p]; k+=1
X=np.array(S+new+[rng.uniform(-2,2,2)])
print(len(X),"M",M_of(X),"gp",gp_check(X),"mcf",maxcentrefree(X))
