
import sys, glob; sys.path.insert(0,'/workspace/p15-erdos827/research/p15'); sys.path.insert(0,'/workspace/p5/scratch'); sys.path.insert(0,'/workspace/merge-n5/research/p10'); sys.path.insert(0,'/workspace/merge-n5/research/p6'); sys.path.insert(0,'/workspace/merge-n5/research/p7')
import numpy as np
from p5_eval import evaluate, gp
try:
    from t import mcf
except Exception as e:
    print('mcf import fail',e); mcf=None
def dense_count(P,tol=1e-9):
    import itertools
    from p5_eval import radii, TRI, classes
    R=radii(P); cnt=0; sizes=[]
    for a in range(37):
        idx=[i for i,t in enumerate(TRI) if a in t]
        for c in classes(R,idx,tol):
            if len(c)>=13: cnt+=1; sizes.append((a,len(c)))
    return cnt,sizes
for f in sys.argv[1:]:
    P=np.load(f); 
    if P.shape!=(37,2): P=P.reshape(-1,2)[:37]
    P=P-P.mean(0); P=P/np.abs(P).max()
    e=evaluate(P,tol=1e-9,full=True); col,cyc=gp(P); dc,sz=dense_count(P)
    mc=mcf(P)[0] if mcf else None
    print(f,'dense',dc,sz,'EX',e['EX'],'Def',e['Def'],'N',e['N'],'D4',e['D4'],'hull',e['hull'],'maxcl',e['maxclass'],
      'gaps: count',e['count_gap'],'energy',e['energy_gap'],'fan',e['fan_gap'],'hull_ok',e['hull_ok'],'two',e['two_ok'],'col %.1e cyc %.1e'%(col,cyc),'mcf',mc,flush=True)
