
import sys; sys.path.insert(0,'/workspace/p10-erdos827/research/p10')
from t import *
import random
def conic_through(pts):
    """general conic coeffs (a,b,c,d,e,f) for ax^2+bxy+cy^2+dx+ey+f through 5 pts (or rect with 4)"""
    pass
def line(p,q):
    # line through p,q: (y1-y2)x - (x1-x2) y + (x1y2-x2y1)=0
    return np.array([p.imag-q.imag, -(p.real-q.real), p.real*q.imag-q.real*p.imag])
def mul(l1,l2):
    a1,b1,c1=l1; a2,b2,c2=l2
    return np.array([a1*a2, a1*b2+a2*b1, b1*b2, a1*c2+a2*c1, b1*c2+b2*c1, c1*c2])
def centre(C):
    a,b,c,d,e,f=C
    M=np.array([[2*a,b],[b,2*c]]); x,y=np.linalg.solve(M,[-d,-e]); return complex(x,y)
def pts_on(C,x):
    a,b,c,d,e,f=C
    # c y^2 + (b x + e) y + (a x^2 + d x + f)=0
    A=c; B=b*x+e; Cc=a*x*x+d*x+f
    if abs(A)<1e-14: return [complex(x,-Cc/B)]
    disc=B*B-4*A*Cc
    if disc<0: return []
    r=math.sqrt(disc); return [complex(x,(-B+r)/(2*A)),complex(x,(-B-r)/(2*A))]
def build(seed,lam=None,verbose=False):
    rng=random.Random(seed)
    s=[rng.uniform(0.3,3.0) for _ in range(12)]
    s[3]=1/(s[0]*s[1]*s[2])
    H1=[complex(t,1/t) for t in s]; H1=H1+[-z for z in H1]
    com=[H1[0],H1[1],H1[2],H1[12+3]]   # s1,s2,s3,-s4: product -1 => orthocentric
    C1=np.array([0,1,0,0,0,-1.0])
    D=mul(line(com[0],com[1]),line(com[2],com[3]))
    if lam is None: lam=rng.uniform(-3,3)
    C2=C1+lam*D
    assert abs(C2[0]+C2[2])<1e-9*np.abs(C2).max(), C2
    m=centre(C2)
    new=[2*m-z for z in com]
    k=0
    while k<4:
        x=m.real+rng.uniform(-4,4); ps=pts_on(C2,x)
        if not ps: continue
        p=rng.choice(ps); new+=[p,2*m-p]; k+=1
    while True:
        ps=pts_on(C2,m.real+rng.uniform(-4,4))
        if ps: new.append(rng.choice(ps)); break
    X=np.array(H1+new); return X
if __name__=="__main__":
    for sd in range(3):
        report("pencil seed%d"%sd, build(sd), brute=(sd==0))
