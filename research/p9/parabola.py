
import itertools, sys
sys.path.insert(0,'/workspace/p9-erdos827/research/p7')
from mcount import Mcount, gp
import numpy as np, random
def Mpar(T):
    n=len(T); M=0
    S=set(T)
    for x,y in itertools.combinations(T,2):
        s=x+y; Q=x*x+y*y+2
        for b in T:
            if b in (x,y): continue
            den=2*b+s
            if abs(den)<1e-12: continue
            c=-(s*b+Q)/den
            for t in T:
                if t not in (x,y,b) and abs(t-c)<1e-9: M+=1
    return M//2
random.seed(1)
T=[random.uniform(-3,3) for _ in range(10)]
# force some solutions: pick x,y,b and add c
x,y,b=T[0],T[1],T[2]; c=-((x+y)*b+x*x+y*y+2)/(2*b+x+y); T.append(c)
P=[complex(t,t*t) for t in T]
print("par",Mpar(T),"geo",Mcount(P,tol=1e-7))

# integer searches


def Mint(K,D):
    S=set(K); M=0
    for X,Y in itertools.combinations(K,2):
        s=X+Y; R=-((X-Y)**2+2*D)
        for B in K:
            if B==X or B==Y: continue
            u=2*B+s
            if u==0 or R%u: continue
            v=R//u
            if (v-s)%2: continue
            C=(v-s)//2
            if C in S and C not in (X,Y,B): M+=1
    return M//2
best=[]
for D in [2,7,12,17,22,27,32,37,42,47,52,57,62,72,77,92,102,122,142,162,182,212,242,302,362,422,482,602,722,842,962,1202,1442,2402]:
    for lo in [-18,-25,-12,-30,-6,0]:
        K=[5*j+1 for j in range(lo,lo+37)]
        m=Mint(K,D)
        best.append((m,D,lo))
best.sort(reverse=True); print(best[:12])
