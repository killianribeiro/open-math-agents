
import itertools, random, sys, json
from fractions import Fraction as F
from collections import Counter
import numpy as np
random.seed(int(sys.argv[1])); G=int(sys.argv[2]); n0=int(sys.argv[3]); CAP=int(sys.argv[4]); n=37
exec(open('orthgreedy_lib.py').read())
def rows(pts):
    P=np.array([[float(a),float(b)] for a,b in pts])
    return P
def max_conic_with(S,h):
    # max # points of S+[h] on a rect conic through h
    pts=S+[h]; P=rows(pts); P=P-P.mean(0); P=P/np.abs(P).max()
    x,y=P[:,0],P[:,1]; Rw=np.stack([x*x-y*y,2*x*y,x,y,np.ones_like(x)],1)
    m=len(pts)-1
    idx=np.array(list(itertools.combinations(range(m),3)))
    M=np.concatenate([np.repeat(Rw[m][None,None,:],len(idx),0),Rw[idx]],1)  # (T,4,5)
    u,s,vt=np.linalg.svd(M)
    best=0
    v=vt[:,4,:]  # (T,5)
    vals=np.abs(Rw@v.T)  # (N,T)
    gen=s[:,3]/s[:,0]>1e-9
    cnt=(vals<1e-9).sum(0)
    if gen.any(): best=cnt[gen].max()
    for t in np.nonzero(~gen)[0]:
        Q=[m]+list(idx[t])
        for e in range(m):
            if e in Q: continue
            M2=Rw[Q+[e]]; _,_,vt2=np.linalg.svd(M2); vv=vt2[4]
            best=max(best,int((np.abs(Rw@vv)<1e-9).sum()))
    return best
S=[]
while len(S)<n0:
    p=(F(random.randint(-G,G)),F(random.randint(-G,G)))
    if ok_add(S,p): S.append(p)
orth=0
while len(S)<n:
    cnt=Counter()
    for t in itertools.combinations(S,3):
        h=orthoc(*t)
        if h is not None and max(abs(h[0]),abs(h[1]))<=4*G and max(h[0].denominator,h[1].denominator)<10**6: cnt[h]+=1
    added=False
    for h,c in cnt.most_common(25):
        if ok_add(S,h) and max_conic_with(S,h)<=CAP:
            S.append(h); orth+=c; added=True; break
    if not added:
        while True:
            p=(F(random.randint(-20*G,20*G),random.randint(1,7)),F(random.randint(-20*G,20*G),random.randint(1,7)))
            if ok_add(S,p) and max_conic_with(S,p)<=CAP: S.append(p); print('rand',flush=True); break
    print(len(S),orth,flush=True)
print("final orth",orth)
json.dump([[str(p[0]),str(p[1])] for p in S],open("capset_%s_%s_%s_%s.json"%tuple(sys.argv[1:5]),"w"))

