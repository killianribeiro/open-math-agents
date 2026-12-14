from mcount import *
import sys
def hpts(ts): return [complex(t,1/t) for t in ts]
def conc(P,tol=1e-9):
    c=0
    for q in itertools.combinations(range(len(P)),4):
        a,b,cc,d=[P[i] for i in q]
        cr=(a-cc)*(b-d)/((a-d)*(b-cc))
        if abs(cr.imag)<tol*abs(cr): c+=1
    return c
def colin(P,tol=1e-9):
    c=0
    for a,b,cc in itertools.combinations(P,3):
        if abs(((b-a).conjugate()*(cc-a)).imag)<tol*abs(b-a)*abs(cc-a): c+=1
    return c
for q in [1.37]:
    ts=[q**k for k in range(-6,6)]; ts=ts+[-t for t in ts]
    X=hpts(ts); print("concyclic",conc(X),"colin",colin(X))
# perturbed geometric: random multiplicative noise
random.seed(5)
for eps in [1e-3,1e-2]:
    ts=[1.37**k*(1+eps*random.uniform(-1,1)) for k in range(-6,6)]; ts=ts+[-t for t in ts]
    X=hpts(ts); print(eps,"gp",gp(X),"M",Mcount(X)); sys.stdout.flush()
