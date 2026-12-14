
import numpy as np, sys, glob, os
sys.path.insert(0,'/workspace/p36-erdos827/research/p34')
from an34 import load, classes
def comp_list(g):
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
files=sorted(glob.glob('/workspace/p36-erdos827/research/p*/*_mp40.txt'))
for f in files:
    X=load(f); G=classes(X)
    D=EX=P=Q=M=Dp=0; longc=[]; tmax=0; ok=True
    for g in G:
        k=len(g); cs=comp_list(g)
        p=sum(1 for t,e in cs if t=='P'); t=k-p; tmax=max(tmax,t)
        D+=t; P+=p; EX+=k*max(0,k-12)
        q=sum(1 for t_,e in cs if t_=='C' and e==4); Q+=q
        for t_,e in cs:
            if (t_=='C' and e!=4) or (t_=='P' and e>=3): longc.append((k,t_,e))
        if k>=13:
            m=len(cs)-1; dp=t-4*q
            M+=m; Dp+=dp
            if k*(k-12) > 108*m+24*dp: ok=False
    lc={}
    for k,t_,e in longc: lc[(t_,e)]=lc.get((t_,e),0)+1
    print(os.path.relpath(f,'/workspace/p36-erdos827/research'),'D',D,'EX',EX,'P',P,'slack',251+21*P-EX,'Q4',Q,'Mbig',M,"D'big",Dp,'f_ok',ok,'tmax',tmax,'long',sorted(lc.items())[:8])
