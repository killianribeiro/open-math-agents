
import sys; sys.path.insert(0,'/workspace/p10-erdos827/research/p10')
from t import *
import random, cmath, collections
def conic_centred(m,p,q):
    """rect conic centred at m through p,q: returns (alpha,F) with Re(alpha w^2)=F, w=z-m"""
    up=(p-m)**2; uq=(q-m)**2
    d=up-uq   # Re(alpha d)=0 -> alpha = i*conj(d) * real
    alpha=1j*np.conj(d); F=(alpha*up).real
    return alpha,F
def pt_on_centred(m,alpha,F,t):
    # u on line Re(alpha u)=F: u = F*conj(alpha)/|alpha|^2 + t*i*conj(alpha)/|alpha|
    u=F*np.conj(alpha)/abs(alpha)**2 + t*1j*np.conj(alpha)/abs(alpha)
    w=cmath.sqrt(u); return m+w, m-w
def build(seed,reflect_c=False):
    rng=random.Random(seed)
    s=[rng.uniform(0.3,3.0) for _ in range(12)]
    H1=[complex(t,1/t) for t in s]; H1=H1+[-z for z in H1]
    a,b,c=H1[0],H1[1],H1[2]
    m=(a+b)/2; al,F=conic_centred(m,a,c)
    X=list(H1)
    if reflect_c: X.append(2*m-c)
    while len(X)<37-1:
        X+=list(pt_on_centred(m,al,F,rng.uniform(-6,6)))
    while len(X)<37: X.append(pt_on_centred(m,al,F,rng.uniform(-6,6))[0])
    return np.array(X[:37])
if __name__=="__main__":
    for rc in [False,True]:
        X=build(0,rc); report("mid reflect_c=%s"%rc,X,brute=False); print(gpvals(X))
