# P24 (focused + POOR-CASE-checked variant: every accepted merge keeps mcf<=12: always grow the largest class first). KEY IDEA. The D-heavy sets of p10/p17 have 76 classes of size 4 (4-cycles) and a 20-dim nontrivial solution family.
# EX only sees classes >= 13, so greedy L-gain merging never merges 4+4. Here we merge vertex-DISJOINT 4-cycle classes
# (same circle about O) into big classes (9 disjoint 4-cycles -> one 36-edge class, EX 864 for 8 equations).
import numpy as np, sys, json, time
sys.path.insert(0,'../p17')
from lib import rho_pairs, classes, value, jac_rho
from build import polish, gp_margin
sys.path.insert(0,'../p10')
from t import mcf
def poor_ok(Y):
    X=np.concatenate([[0],1/np.conj(Y)]); return mcf(X)[0]<=12
def nullity(Y,cl,I,J):
    _,_,rho=rho_pairs(Y); Jm=jac_rho(Y,I,J)
    R=np.array([(Jm[e]-Jm[c[0]])/rho[c[0]] for c in cl for e in c[1:]])
    s=np.linalg.svd(R,compute_uv=False); return 72-(s>1e-8*s[0]).sum()
def verts(c,I,J): return set(int(I[e]) for e in c)|set(int(J[e]) for e in c)
def run(Yfile,seed,T,out,gpthr=1e-8):
    rng=np.random.default_rng(seed)
    Y=np.load(Yfile); I,J,rho=rho_pairs(Y)
    cl=[list(map(int,c)) for c in classes(rho,1e-9) if len(c)>=2]
    base=value(Y,1e-9,ret=True)[:3]
    print('start',base,'nullity',nullity(Y,cl,I,J),flush=True)
    t0=time.time(); groups=[]  # each group: list of indices into cl merged
    merged=[[i] for i in range(len(cl))]
    bestL=base[0]
    fails=set()
    while time.time()-t0<T:
        # current classes
        cur=[sum((cl[i] for i in g),[]) for g in merged]
        _,_,rho=rho_pairs(Y)
        V=[verts(c,I,J) for c in cur]
        # candidate merges: pairs of current classes with disjoint vertex sets, prefer the one making largest class, near rho
        cands=[]
        for a in range(len(cur)):
            for b in range(a+1,len(cur)):
                if V[a]&V[b]: continue
                key=(tuple(sorted(merged[a])),tuple(sorted(merged[b])))
                if key in fails: continue
                k=len(cur[a])+len(cur[b])
                gap=abs(np.log(rho[cur[a][0]]/rho[cur[b][0]]))
                cands.append((-(k + 0.1*max(len(cur[a]),len(cur[b])))+ 30*gap + rng.random()*2, a,b,key))
        if not cands: break
        cands.sort()
        big=max(range(len(cur)),key=lambda i:len(cur[i]))
        foc=[c for c in cands if big in (c[1],c[2])]
        cands=foc[:80]+[c for c in cands if big not in (c[1],c[2])]
        ok=False
        for sc,a,b,key in cands[:100]:
            newm=[g for i,g in enumerate(merged) if i not in (a,b)]+[merged[a]+merged[b]]
            newc=[sum((cl[i] for i in g),[]) for g in newm]
            Z,r=polish(Y,newc,I,J,iters=40)
            if r<1e-12:
                gm=gp_margin(Z)
                if min(gm)>gpthr and poor_ok(Z):
                    L=value(Z,1e-9,ret=True)
                    Y=Z;merged=newm;ok=True
                    big=sorted([len(c) for c in newc],reverse=True)[:6]
                    print('%.0fs merge -> L=%d EX=%d D=%d  gp=(%.1e,%.1e) top sizes %s nullity %d'%(time.time()-t0,L[0],L[1],L[2],gm[0],gm[1],big,nullity(Y,newc,I,J)),flush=True)
                    if L[0]>bestL: bestL=L[0]; np.save(out,Y)
                    break
            fails.add(key)
        if not ok: break
    print('final best L',bestL,flush=True)
if __name__=='__main__':
    run(sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),sys.argv[4])
