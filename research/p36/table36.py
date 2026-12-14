
import numpy as np, sys, os
sys.argv=[sys.argv[0]]
sys.path.insert(0,'/workspace/p36-erdos827/research/p36'); sys.path.insert(0,'/workspace/p36-erdos827/research/p34')
from an34 import load, classes
from rig36 import gradR
from census36 import comp_list
fs=['p30/poor_3big_30_30_22','p30/poor_30_28','p30/poor_26_20_20','p30/poor_3big_22_22_20','p30/poor_24_D322','p31/p31_c20','p31/p31_merge4','p33/rec33_D351','p33/rec33_D349']
print('config | D | EX | L | Q4 | M_big | E_big | 108E | c=rank(incid) | rank(all) | E+c | D/c')
for f in fs:
    X=load('/workspace/p36-erdos827/research/'+f+'_mp40.txt'); G=classes(X)
    D=EX=Q=0; E=0; Mb=0; inc=[]; allr=[]
    for g in G:
        k=len(g); cs=comp_list(g); p=sum(1 for t,e in cs if t=='P'); D+=k-p; EX+=k*max(0,k-12)
        q=sum(1 for t,e in cs if t=='C' and e==4); Q+=q
        if k>=13:
            tprime=(k-p)-4*q; E+=len(cs)-1+tprime; Mb+=len(cs)-1
        if k<2: continue
        gr={(i,j):gradR(X,0,i,j)/r for r,i,j in g}
        adj={}
        for _,i,j in g: adj.setdefault(i,[]).append((i,j)); adj.setdefault(j,[]).append((i,j))
        for v,es in adj.items():
            if len(es)==2: inc.append(gr[es[0]]-gr[es[1]])
        ks=list(gr); allr+= [gr[e]-gr[ks[0]] for e in ks[1:]]
    def rk(J):
        s=np.linalg.svd(np.array(J),compute_uv=False); return int((s>1e-9*s[0]).sum())
    c=rk(inc); ra=rk(allr)
    print(f.split('/')[1],'|',D,'|',EX,'|',EX+21*D,'|',Q,'|',Mb,'|',E,'|',108*E,'|',c,'|',ra,'|',E+c,'|',round(D/c,2))
