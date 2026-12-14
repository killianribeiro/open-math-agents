
import itertools, random, sys
from fractions import Fraction as F
from collections import Counter
random.seed(int(sys.argv[1])); n=37
def orthoc(a,b,c):
    # solve (h-a).(b-c)=0, (h-b).(a-c)=0
    a1,a2=b[0]-c[0],b[1]-c[1]; r1=a[0]*a1+a[1]*a2
    b1,b2=a[0]-c[0],a[1]-c[1]; r2=b[0]*b1+b[1]*b2
    det=a1*b2-a2*b1
    if det==0: return None
    return ((r1*b2-a2*r2)/det, (a1*r2-r1*b1)/det)
def col(p,q,r): return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])==0
def cyc(p,q,r,s):
    M=[[x[0]**2+x[1]**2,x[0],x[1],1] for x in (p,q,r,s)]
    # 4x4 det
    def det(m):
        if len(m)==1: return m[0][0]
        return sum(((-1)**j)*m[0][j]*det([row[:j]+row[j+1:] for row in m[1:]]) for j in range(len(m)))
    return det(M)==0
def ok_add(S,p):
    if p in S: return False
    for q,r in itertools.combinations(S,2):
        if col(p,q,r): return False
    for q,r,s in itertools.combinations(S,3):
        if cyc(p,q,r,s): return False
    return True
G=int(sys.argv[2])
S=[]
while len(S)<int(sys.argv[3]):
    p=(F(random.randint(-G,G)),F(random.randint(-G,G)))
    if ok_add(S,p): S.append(p)
orth=0
while len(S)<n:
    cnt=Counter()
    for t in itertools.combinations(S,3):
        h=orthoc(*t)
        if h is not None and max(abs(h[0]),abs(h[1]))<=4*G: cnt[h]+=1
    added=False
    for h,c in cnt.most_common(400):
        if ok_add(S,h):
            S.append(h); orth+=c; added=True; break
    if not added:
        while True:
            p=(F(random.randint(-G,G)),F(random.randint(-G,G)))
            if ok_add(S,p): S.append(p); break
    print(len(S),orth,flush=True)
print("final orth",orth)
import json
json.dump([[str(p[0]),str(p[1])] for p in S],open("orthset_%s_%s_%s.json"%(sys.argv[1],sys.argv[2],sys.argv[3]),"w"))

