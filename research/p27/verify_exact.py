
import json, itertools, sys
from fractions import Fraction as F
import numpy as np
S=[(F(a),F(b)) for a,b in json.load(open(sys.argv[1]))]
n=len(S); assert n==37 and len(set(S))==37
def cross(p,q,r): return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
def d2(p,q): return (p[0]-q[0])**2+(p[1]-q[1])**2
def det(m):
    if len(m)==1: return m[0][0]
    return sum(((-1)**j)*m[0][j]*det([row[:j]+row[j+1:] for row in m[1:]]) for j in range(len(m)) if m[0][j]!=0)
col=sum(1 for t in itertools.combinations(S,3) if cross(*t)==0)
R2={}
for t in itertools.combinations(range(n),3):
    p,q,r=(S[i] for i in t)
    R2[t]=d2(p,q)*d2(q,r)*d2(r,p)/(4*cross(p,q,r)**2)
cyc=0; orth=0; esum=0; ehist={}
for Q in itertools.combinations(range(n),4):
    P=[S[i] for i in Q]
    if det([[x[0]**2+x[1]**2,x[0],x[1],F(1)] for x in P])==0: cyc+=1
    a,b,c,d=P
    dot=lambda u,v,w,z:(u[0]-v[0])*(w[0]-z[0])+(u[1]-v[1])*(w[1]-z[1])
    if dot(a,b,c,d)==0 and dot(a,c,b,d)==0: orth+=1
    rs=[R2[t] for t in itertools.combinations(Q,3)]
    e=sum(1 for x,y in itertools.combinations(rs,2) if x==y)
    esum+=e; ehist[e]=ehist.get(e,0)+1
# deficit as in Lean: pairCount(B)= ordered pairs of distinct triples containing B with equal radius
deficit=0; maxpc=0
for B in itertools.combinations(range(n),2):
    rs=[R2[tuple(sorted(B+(k,)))] for k in range(n) if k not in B]
    pc=sum(1 for x,y in itertools.permutations(rs,2) if x==y)
    maxpc=max(maxpc,pc); deficit+=max(0,34-pc)
print("collinear triples",col,"concyclic 4-sets",cyc,"orth",orth,"sum e(Q)",esum,"e-hist",dict(sorted(ehist.items())),"max pairCount",maxpc,"deficit",deficit)
# poor-case check: find a 5-set with distinct circumradii
for Y in itertools.combinations(range(n),5):
    rs=[R2[t] for t in itertools.combinations(Y,3)]
    if len(set(rs))==10: print("rainbow 5-set exists, e.g.",Y); break
else: print("NO rainbow 5-set (poor)")

