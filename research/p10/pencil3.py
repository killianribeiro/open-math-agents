
import sys; sys.path.insert(0,'/workspace/p10-erdos827/research/p10')
from t import *
from pencil import line, mul, centre, pts_on
import random, collections
def rect_through3(a,b,c,lam):
    # pencil through a,b,c and orthocentre h: degenerate members (ab)(ch) and (ac)(bh)
    # orthocentre
    def orth(a,b,c):
        # solve (h-a).(b-c)=0,(h-b).(a-c)=0
        M=np.array([[ (b-c).real,(b-c).imag],[(a-c).real,(a-c).imag]])
        r=[ (a*np.conj(b-c)).real, (b*np.conj(a-c)).real]
        x,y=np.linalg.solve(M,r); return complex(x,y)
    h=orth(a,b,c)
    D1=mul(line(a,b),line(c,h)); D2=mul(line(a,c),line(b,h))
    D1/=np.linalg.norm(D1); D2/=np.linalg.norm(D2)
    return D1+lam*D2, h
def build(seed,nnew_pairs=5,single=False):
    rng=random.Random(seed)
    s=[rng.uniform(0.3,3.0) for _ in range(12)]
    H1=[complex(t,1/t) for t in s]; H1=H1+[-z for z in H1]
    com=[H1[0],H1[1],H1[2]]
    C2,h=rect_through3(*com,rng.uniform(-3,3))
    m=centre(C2); new=[2*m-z for z in com]
    k=0
    while k<nnew_pairs:
        ps=pts_on(C2,m.real+rng.uniform(-4,4))
        if not ps: continue
        p=rng.choice(ps); new+=[p,2*m-p]; k+=1
    X=H1+new
    while len(X)<37:
        ps=pts_on(C2,m.real+rng.uniform(-4,4)) if single else [complex(rng.uniform(-3,3),rng.uniform(-3,3))]
        if ps: X.append(rng.choice(ps))
    return np.array(X)
if __name__=="__main__":
    for sd in range(2):
        X=build(sd); m=report("p3 seed%d"%sd, X, brute=(sd==0))
        b,con=mcf(X); print(collections.Counter((c[1],c[2]) for c in con))
