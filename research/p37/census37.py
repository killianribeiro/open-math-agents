import numpy as np, sys, glob, os
sys.path.insert(0,'/workspace/p36-erdos827/research/p34')
from an34 import load, classes
def comps(g):
    adj={}
    for _,i,j in g: adj.setdefault(i,[]).append(j); adj.setdefault(j,[]).append(i)
    seen=set(); out=[]
    for v in adj:
        if v in seen: continue
        st=[v]; c=[]; seen.add(v)
        while st:
            u=st.pop(); c.append(u)
            for w in adj[u]:
                if w not in seen: seen.add(w); st.append(w)
        e=sum(len(adj[u]) for u in c)//2
        out.append(('C' if e==len(c) else 'P', e))
    return out
seen=set()
files=sorted(glob.glob('/workspace/p3*-erdos827/research/p*/*_mp40.txt'))
print('file D EX E4/4 E36 27E4+21D(<=13481) EX+21D')
for f in files:
    b=os.path.basename(f)
    if b in seen: continue
    seen.add(b)
    X=load(f); G=classes(X)
    D=EX=E4=E36=0
    for g in G:
        k=len(g); cs=comps(g); p=sum(1 for t,e in cs if t=='P'); D+=k-p; EX+=k*max(0,k-12)
        q=sum(1 for t,e in cs if t=='C' and e==4)
        if k>=13:
            E4+=4*k-4-12*q
            E36+=(len(cs)-1)+(k-p-4*q)
    print(b.replace('_mp40.txt',''),D,EX,E4/4,E36,27*E4+21*D,EX+21*D)
