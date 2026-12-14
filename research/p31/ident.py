
import numpy as np
rng=np.random.default_rng(1)
def R(a,b,c):
    A=abs(b-c);B=abs(a-c);C=abs(a-b); s=abs(((b-a).conjugate()*(c-a)).imag)/2
    return A*B*C/(4*s)
for trial in range(5):
    # hyperbola xy=k rotated by th, centred h
    k=rng.normal(); th=rng.uniform(0,np.pi); h=complex(*rng.normal(size=2))
    pt=lambda t: h+np.exp(1j*th)*complex(t,k/t)
    a,p,q=(pt(t) for t in rng.normal(size=3)*2)
    ps=2*h-p; qs=2*h-q
    print([round(R(a,x,y),6) for x,y in [(p,q),(ps,qs),(p,qs),(ps,q)]])
